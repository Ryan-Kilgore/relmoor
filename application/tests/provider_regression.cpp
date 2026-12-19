#include "pg/credential.h"
#include "provider/provider_state.hpp"
#include <cstdio>

extern "C" void harness_credential_cleanse(HarnessCredential *value)
{
    if (value) explicit_bzero(value, sizeof(*value));
}

void check_provider_validation();

namespace {
bool oauth_callback(harness::Reactor &reactor)
{
    using harness::Provider;
    alignas(std::max_align_t) std::byte storage[1024 * 1024];
    std::pmr::monotonic_buffer_resource memory(storage, sizeof(storage), std::pmr::null_memory_resource());
    Provider::LoadDone pending;
    Provider provider(reactor, {
        .context = &pending,
        .load = [](void *context, const Provider::Scope &, Provider::LoadDone done) {
            *static_cast<Provider::LoadDone *>(context) = std::move(done);
        },
        .update = [](void *, harness::OwnedCredential, std::uint64_t, Provider::UpdateDone) {
            throw std::runtime_error("OAuth denial wrote a credential");
        },
    }, memory);

    HarnessCredential credential{};
    credential.owner[0] = 1;
    credential.credential_id[0] = 2;
    credential.credential_version = 1;
    credential.provider_kind = HARNESS_CREDENTIAL_OAUTH_CODEX;
    Provider::Scope scope{{1}, {2}};
    relmoor::wire::ControlReply reply;
    const auto capture = [&](relmoor::wire::ControlReply result) { reply = std::move(result); };
    relmoor::wire::ControlRequest request;
    request.set_request_id("oauth");
    request.mutable_login_start()->set_loopback_port(65535);
    provider.control(scope, request, Provider::Reply(memory, capture));
    if (!pending || reply.has_login_challenge()) return false;
    std::exchange(pending, {})(HARNESS_CREDENTIAL_OK, &credential);
    if (!reply.has_login_challenge() || reply.request_id() != request.request_id()) return false;
    auto url = std::string_view(reply.login_challenge().authorization_url());
    if (!url.contains("redirect_uri=http%3A%2F%2F127.0.0.1%3A65535%2Fauth%2Fcallback")) return false;
    const auto state_at = url.find("&state=");
    if (state_at == url.npos) return false;
    const auto state = url.substr(state_at + 7, 43);
    request.mutable_login_result()->set_state(state.data(), state.size());
    request.mutable_login_result()->set_error("access_denied");
    provider.control(scope, request, Provider::Reply(memory, capture));
    if (!pending || reply.has_failure()) return false;
    std::exchange(pending, {})(HARNESS_CREDENTIAL_OK, &credential);
    return reply.has_failure() && reply.failure().kind() == relmoor::wire::Failure::FORBIDDEN &&
        reply.request_id() == request.request_id();
}
} // namespace

int main()
{
    using namespace harness;
    check_provider_validation();
    Reactor reactor;
    auto &memory = *std::pmr::new_delete_resource();
    unsigned loads = 0, completions = 0;
    const ResponsesView request{"gpt-5", "[]", {}, "fixture"};
    for (bool with_loader : {false, true}) {
        Provider::Credentials credentials;
        credentials.context = &loads;
        if (with_loader) credentials.load = [](void *context, const auto &, auto done) {
            ++*static_cast<unsigned *>(context);
            done(HARNESS_CREDENTIAL_ABORTED, nullptr);
        };
        Provider provider(reactor, std::move(credentials));
        Provider::Scope scope{};
        scope.owner[0] = !with_loader;
        for (unsigned i = 1; i <= 2 * provider_internal::max_pending; ++i) {
            provider.infer(i, 1, scope, request, {}, Provider::Complete(memory, [&](Provider::Result result) {
                if (result.error.kind != relmoor::wire::Failure::INVALID)
                    throw std::runtime_error("invalid owner/loader consumed inference capacity");
                ++completions;
            }));
        }
        if (with_loader) {
            scope.owner[0] = 1;
            provider.infer(1, 1, scope, request, {}, Provider::Complete(memory, [&](auto) { ++completions; }));
        }
    }
    if (completions != 4 * provider_internal::max_pending + 1 || loads != 1) return 1;
    json::Pool events, arguments;
    provider_internal::Sse parser(arguments);
    parser.consume(events, "event: response.output_text.delta\nevent: " + std::string(512, 'x') +
                   "\ndata: {\"delta\":\"stale\"}\n\n", 0);
    if (parser.has_delta()) return 1;
    parser.consume(events, "event: response.output_text.delta\ndata: {\"delta\":\"ok\"}\n\n", 0);
    if (!parser.preview || parser.preview->bytes != "ok") return 1;
    if (!oauth_callback(reactor)) return 1;
    std::puts("PASS: invalid provider submissions completed once, capacity stayed usable, SSE type recovered");
    std::puts("PASS: deferred OAuth callbacks retained state in a bounded arena");
}
