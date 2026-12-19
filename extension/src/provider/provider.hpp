#pragma once

#include "provider/credential.hpp"
#include "pg/memory/callback.hpp"
#include "harness.pb.h"
#include "reactor.hpp"
#include <array>
#include <cstdint>
#include <memory>
#include <memory_resource>
#include <string>
#include <string_view>
#include <vector>


struct HarnessCredential;
namespace harness {
struct ResponsesView;

class Provider {
public:
    struct Scope {
        std::array<std::uint8_t, 16> owner{}, credential_id{};
        bool operator==(const Scope &) const = default;
    };
    using LoadDone = PmrCallback<void(int, const HarnessCredential *)>;
    using UpdateDone = PmrCallback<void(int, std::uint64_t, HarnessCredential *)>;
    struct Credentials {
        // Complete exactly once, inline or later on the owning worker (even
        // on admission failure). The load result is lent during its callback;
        // the mailbox owns each update until its completion callback returns.
        void *context = nullptr;
        void (*load)(void *, const Scope &, LoadDone) = nullptr;
        void (*update)(void *, OwnedCredential, std::uint64_t, UpdateDone) = nullptr;
    };
    struct Call { std::pmr::string id, action, arguments; };
    struct Error {
        relmoor::wire::Failure::Kind kind = relmoor::wire::Failure::KIND_UNSPECIFIED;
        const char *detail = ""; // Static, sanitized diagnostic.
        unsigned retry_after_seconds = 0;
    };
    struct Usage {
        std::uint64_t input_tokens = 0, output_tokens = 0, cached_input_tokens = 0, reasoning_tokens = 0, duration_ms = 0;
    };
    struct Result {
        explicit Result(std::pmr::memory_resource &memory)
            : output(&memory), display_text(&memory), model(&memory), calls(&memory) {}
        Result(Result &&) = default;
        Result &operator=(Result &&) = default;
        std::pmr::string output, display_text, model;
        std::pmr::vector<Call> calls;
        Usage usage;
        Error error;
        bool openai_compatible = false;
    };
    using Reply = PmrCallback<void(relmoor::wire::ControlReply)>;
    struct PreviewDelta {
        std::uint64_t execution;
        std::uint32_t epoch;
        std::string_view bytes, call_id, action;
    };
    // The transfer owns these fields until the callback returns.
    using Preview = PmrCallback<void(const PreviewDelta &)>;
    using Complete = PmrCallback<void(Result)>;

    Provider(Reactor &, Credentials, std::pmr::memory_resource &memory = *std::pmr::new_delete_resource());
    ~Provider();
    Provider(const Provider &) = delete;
    Provider &operator=(const Provider &) = delete;

    // A zero credential_id selects only this owner's default. Callers supply
    // verified or durable scope and retire credential callbacks before teardown.
    void control(const Scope &, const relmoor::wire::ControlRequest &, Reply);
    void infer(std::uint64_t execution, std::uint32_t epoch, const Scope &,
                  const ResponsesView &, Preview, Complete);
    void cancel(std::uint64_t execution);
    void complete_io(const Reactor::Completion &) noexcept;
    bool progress(MonoTime, bool allow_inference = true);
    void arm() noexcept;
    const char *fault() const noexcept;
    std::optional<MonoTime> expiry() const noexcept;
private:
    class Impl;
    struct DestroyImpl {
        std::pmr::memory_resource &memory;
        void operator()(Impl *) const noexcept;
    };
    std::unique_ptr<Impl, DestroyImpl> impl_;
};
}
