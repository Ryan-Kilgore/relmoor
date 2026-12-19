#pragma once

#include "provider/provider.hpp"
#include "owned_handle.hpp"
#include "pg/identity.h"
#include "provider/projection.hpp"
#include "provider/responses.hpp"
#include "provider/http.hpp"
#include "provider/identity.hpp"
#include "provider/stream.hpp"

#include <curl/curl.h>
#include <openssl/crypto.h>
#include <openssl/evp.h>
#include <openssl/rand.h>

#include <algorithm>
#include <array>
#include <cerrno>
#include <charconv>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <expected>
#include <initializer_list>
#include <limits>
#include <optional>
#include <stdexcept>
#include <unordered_map>
#include <utility>
#include <vector>

#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
extern "C" void harness_fixture_login_verified(bool) __attribute__((weak));
extern "C" bool harness_fixture_fail_cancel(std::uint64_t) __attribute__((weak));
#endif

namespace harness::provider_internal {
using Failure = relmoor::wire::Failure;
using Error = Provider::Error;
using Clock = std::chrono::steady_clock;
using namespace std::chrono_literals;

constexpr std::string_view resource = "https://api.openai.com/v1";
constexpr std::string_view registration = "dynamic_agent_client";
constexpr std::string_view scopes = "openid profile email offline_access resource.invoke chatgpt.tokens.use.direct";
constexpr std::size_t max_document = 8 * 1024 * 1024;
constexpr std::size_t max_control_response = 256 * 1024;
constexpr std::size_t max_catalog_response = 8 * 1024 * 1024;
constexpr std::size_t max_pending = 32;
constexpr unsigned max_models = 128;
constexpr std::size_t max_request = 24 * 1024 * 1024;
constexpr std::size_t max_start = 18 * 1024 * 1024;
constexpr std::size_t max_owners = 8;

struct Endpoints {
    std::pmr::string authorize, token, jwks, models, responses;
    const char *protocol = "https";

    explicit Endpoints(std::pmr::memory_resource &);
};

struct OAuthRequest {
    std::pmr::string state, nonce, verifier, redirect, client;
    Clock::time_point deadline;
};

enum class HttpMode { api, oauth };

struct Transfer {
    using Done = PmrCallback<void(Transfer &, CURLcode)>;
    using Easy = OwnedHandle<CURL, curl_easy_cleanup>;
    OwnedHandle<curl_slist, curl_slist_free_all> headers;
    Easy easy;
    std::uint64_t serial = 0;
    std::uint64_t execution = 0;
    long status = 0;
    unsigned retry = 0;
    std::pmr::string payload, body;
    const std::size_t success_body_limit;
    const HttpMode mode;
    bool compact = false;
    std::optional<Sse> sse;
    std::optional<CURLcode> completion;
    Done done;
    bool limit = false;
    bool paused = false;
    const bool *allow_inference;
    json::Pool &json_pool;

    Transfer(Easy handle, std::uint64_t id, std::pmr::string data, std::size_t body_limit, const bool *allow,
             json::Pool &pool, HttpMode kind, json::Pool &arguments, std::pmr::memory_resource &memory)
        : easy(std::move(handle)), execution(id), payload(std::move(data), &memory), body(&memory),
          success_body_limit(body_limit), mode(kind),
          allow_inference(allow), json_pool(pool) {
        if (execution) sse.emplace(arguments, memory);
    }
    Transfer(const Transfer &) = delete;
    Transfer &operator=(const Transfer &) = delete;
    ~Transfer();

    bool header(const char *value);

    static std::size_t write(char *data, std::size_t size, std::size_t items, void *context) noexcept;

    static std::size_t read_header(char *data, std::size_t size, std::size_t items, void *context) noexcept;
};

using Id = decltype(Provider::Scope::owner);
// The error code borrows the pool until the next read.
std::string_view read_api_error(json::Pool &pool, std::string_view body);
std::optional<Error> transport_failure(const Transfer &request, CURLcode status, json::Pool &pool);
std::pmr::string provider_url(std::string_view base, std::string_view suffix, std::pmr::memory_resource &);
Id id(const std::uint8_t (&bytes)[16]);
Error credential_failure(int status);
Error provider_busy();
void fail(const Provider::Reply &reply, relmoor::wire::ControlReply response, Error error);
void account(relmoor::wire::ControlReply &response, const HarnessCredential *credential);
bool usable_scopes(std::string_view value);
} // namespace harness::provider_internal

namespace harness {
using namespace provider_internal;
class Provider::Impl {
public:
    Impl(Reactor &reactor, Credentials credentials, std::pmr::memory_resource &memory)
        : memory_(memory), load_queue_(&memory), endpoints_(memory), sockets_(reactor), json_pool_(memory), arguments_(memory),
          transfer_nodes_({.largest_required_pool_block = 2 * sizeof(Transfer)}, &memory),
          active_(&transfer_nodes_), inferences_(&memory),
          credentials_(std::move(credentials)), attempts_(&memory) {
        active_.reserve(transfer_limit);
        load_queue_.reserve(max_pending);
        inferences_.reserve(max_pending);
        attempts_.reserve(max_owners);
        fault_ = sockets_.initialize();
    }

    ~Impl();

    void control(const Scope &, const relmoor::wire::ControlRequest &, Reply);
    void infer(std::uint64_t, std::uint32_t, const Scope &, const ResponsesView &, Preview, Complete);

    void cancel(std::uint64_t execution);

    void complete_io(const Reactor::Completion &c) noexcept { sockets_.complete(c); }
    std::optional<MonoTime> expiry() const noexcept { return sockets_.deadline(); }
    const char *fault() const noexcept { return fault_; }

    bool progress(MonoTime now, bool allow_inference);
    void arm() noexcept { sockets_.arm(); }

private:
    void drain();

    struct Inference {
        std::uint64_t execution, serial;
        std::uint32_t epoch;
        CURL *easy = nullptr;
        std::pmr::string request;
        std::pmr::string model;
        Preview preview;
        Complete complete;
        Clock::time_point started{};
        bool openai_compatible = false;
    };
    struct Attempt {
        Scope requested, resolved;
        std::uint64_t version;
        OAuthRequest oauth;
    };
    using Access = PmrCallback<void(const HarnessCredential *, Error)>;

    struct QueuedLoad {
        Scope scope;
        std::uint64_t execution = 0, serial = 0;
    };
    bool acquire(const Scope &);
    void release(const Scope &);
    void begin_load(Scope, std::uint64_t, std::uint64_t);
    std::pmr::memory_resource &memory_;
    std::pmr::vector<QueuedLoad> load_queue_;
    void load(const Scope &, Access);
    void update(OwnedCredential, Access);
    void access(const HarnessCredential &, Access);
    void login_start(const Scope &, const HarnessCredential &, unsigned, Reply, relmoor::wire::ControlReply);
    void login_result(const Scope &, const HarnessCredential &, const relmoor::wire::LoginResult &, Reply,
                      relmoor::wire::ControlReply);
    void verify_login(Attempt, OwnedCredential, Reply, relmoor::wire::ControlReply);
    void models(const HarnessCredential &, Reply, relmoor::wire::ControlReply);
    void drain(CURL *, std::uint64_t);
    void finish(std::uint64_t, Result);

    Endpoints endpoints_;
    CurlSockets sockets_;
    // The worker drives transfers serially; a parsed view never escapes a callback.
    json::Pool json_pool_;
    json::Pool arguments_;
    static constexpr std::size_t transfer_limit = 2 * max_pending + 4;
    using Transfers = std::pmr::unordered_map<CURL *, Transfer>;
    // libcurl borrows node addresses until detach removes the easy handle.
    std::pmr::unsynchronized_pool_resource transfer_nodes_;
    Transfers active_;
    std::pmr::vector<Inference> inferences_;
    auto inference(std::uint64_t execution) { return std::ranges::find(inferences_, execution, &Inference::execution); }
    Credentials credentials_;
    std::array<std::array<std::uint8_t, 16>, max_owners> jobs_{};
    std::pmr::vector<Attempt> attempts_;
    std::uint64_t serial_ = 0, last_resumed_ = 0;
    bool detach_failed_ = false;
    bool allow_inference_ = true;
    const char *fault_ = nullptr;

    enum class TransferStartError { capacity, easy_init, configuration, multi_add };

    std::expected<CURL *, TransferStartError>
    start(const std::pmr::string &url, std::pmr::string payload, std::string_view bearer, const char *content_type,
          std::uint64_t execution = 0, std::size_t body_limit = max_control_response, HttpMode mode = HttpMode::api,
          std::string_view ca = {}, const char *protocol = nullptr);

    std::expected<Transfers::node_type, CURLMcode> detach(CURL *easy);
};

} // namespace harness
