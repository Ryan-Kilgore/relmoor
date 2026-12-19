#include "provider/provider_state.hpp"

namespace harness::provider_internal {
Endpoints::Endpoints(std::pmr::memory_resource &memory)
    : authorize("https://auth.openai.com/api/accounts/authorize", &memory),
      token("https://auth.openai.com/api/accounts/oauth/token", &memory),
      jwks("https://auth.openai.com/.well-known/jwks.json", &memory),
      models("https://api.openai.com/v1/models", &memory),
      responses("https://api.openai.com/v1/responses", &memory) {
#ifdef RELMOOR_PROVIDER_TEST_FIXTURE
    if (const char *configured = std::getenv("RELMOOR_PROVIDER_TEST_BASE_URL")) {
        const std::string_view base = configured;
        constexpr std::string_view prefix = "http://127.0.0.1:";
        if (!base.starts_with(prefix)) throw std::runtime_error("Invalid provider fixture URL");
        const auto port = base.substr(prefix.size());
        unsigned value = 0;
        const auto [ptr, error] = std::from_chars(port.data(), port.data() + port.size(), value);
        if (error != std::errc{} || ptr != port.data() + port.size() || value == 0 || value > 65535)
            throw std::runtime_error("Invalid provider fixture URL");
        authorize.assign(base).append("/api/accounts/authorize");
        token.assign(base).append("/api/accounts/oauth/token");
        jwks.assign(base).append("/.well-known/jwks.json");
        models.assign(base).append("/v1/models");
        responses.assign(base).append("/v1/responses");
        protocol = "http";
    }
#endif
}
} // namespace harness::provider_internal

namespace harness {
Provider::Provider(Reactor &reactor, Credentials credentials, std::pmr::memory_resource &memory)
    : impl_(std::pmr::polymorphic_allocator<Impl>(&memory).new_object<Impl>(
          reactor, std::move(credentials), memory), DestroyImpl{memory}) {}
void Provider::DestroyImpl::operator()(Impl *impl) const noexcept {
    std::pmr::polymorphic_allocator<Impl>(&memory).delete_object(impl);
}
Provider::~Provider() = default;
void Provider::control(const Scope &scope, const relmoor::wire::ControlRequest &request, Reply reply) {
    impl_->control(scope, request, std::move(reply));
}
void Provider::infer(std::uint64_t execution, std::uint32_t epoch, const Scope &scope, const ResponsesView &request,
                     Preview preview, Complete complete) {
    impl_->infer(execution, epoch, scope, request, std::move(preview), std::move(complete));
}
void Provider::cancel(std::uint64_t execution) { impl_->cancel(execution); }
void Provider::complete_io(const Reactor::Completion &c) noexcept { impl_->complete_io(c); }
bool Provider::progress(MonoTime now, bool allow_inference) { return impl_->progress(now, allow_inference); }
void Provider::arm() noexcept { impl_->arm(); }
const char *Provider::fault() const noexcept { return impl_->fault(); }
std::optional<MonoTime> Provider::expiry() const noexcept { return impl_->expiry(); }
} // namespace harness
