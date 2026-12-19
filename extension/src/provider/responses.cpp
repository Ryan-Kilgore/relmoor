#include "provider/provider_state.hpp"

namespace harness::provider_internal {
bool encode_request(const ResponsesView &request, std::pmr::string &data) {
    const auto tools = request.tools.value_or(std::string_view{});
    constexpr auto raw_limit = max_start;
    constexpr auto serialized_limit = max_request;
    if (request.input.size() > raw_limit || tools.size() > raw_limit - request.input.size()) return false;
    const auto remaining = raw_limit - request.input.size() - tools.size();
    if (request.model.size() > remaining || request.instructions.size() > remaining - request.model.size())
        return false;
    data.reserve(std::min(serialized_limit, request.input.size() + tools.size() +
        request.model.size() + request.instructions.size() + 128));
    json::BasicWriter out(data, serialized_limit);
    out.object();
    out.text("model", request.model);
    if (request.tools) out.raw("tools", *request.tools);
    out.text("instructions", request.instructions);
    out.boolean("stream", true);
    out.boolean("store", false);
    out.raw("include", R"(["reasoning.encrypted_content"])");
    out.raw("input", request.input);
    out.end();
    return out.finish();
}
} // namespace harness::provider_internal

namespace harness {
void Provider::Impl::infer(std::uint64_t execution, std::uint32_t epoch, const Scope &scope,
                              const ResponsesView &request, Preview preview, Complete complete) {
    const auto reject = [&](Error error) {
        Result result(memory_);
        result.error = std::move(error);
        complete(std::move(result));
    };
    if (!execution || !epoch || inference(execution) != inferences_.end()) {
        reject(failure(Failure::CONFLICT, "Invalid or already pending inference identity."));
        return;
    }
    if (scope.owner == Id{} || !credentials_.load) {
        reject(failure(Failure::INVALID, "Inference requires an owner and credential loader."));
        return;
    }
    if (!projection::valid_model(request.model) || !request.input.starts_with('[') ||
        (request.tools && !request.tools->starts_with('['))) {
        reject(failure(Failure::INVALID, "The controller supplied an invalid Responses request."));
        return;
    }
    if (inferences_.size() >= max_pending) {
        reject(provider_busy());
        return;
    }
    std::pmr::string data(&memory_);
    if (!encode_request(request, data)) {
        reject(failure(Failure::INVALID, "The Responses request exceeds its byte limit."));
        return;
    }
    const auto serial = ++serial_;
    inferences_.push_back(Inference{execution, serial, epoch, nullptr, std::move(data),
        std::pmr::string(request.model, &memory_), std::move(preview), std::move(complete)});
    if (acquire(scope)) {
        begin_load(scope, execution, serial);
    } else {
        load_queue_.push_back({scope, execution, serial});
    }
}

void Provider::Impl::begin_load(Scope scope, std::uint64_t execution, std::uint64_t serial) {
    load(scope, Access{memory_, [this, scope, execution, serial](const HarnessCredential *value, Error error) mutable {
        const auto current = inference(execution);
        if (current == inferences_.end() || current->serial != serial) {
            release(scope);
            return;
        }
        if (!value) {
            release(scope);
            Result result(memory_);
            result.error = std::move(error);
            finish(execution, std::move(result));
            return;
        }
        access(*value, Access{memory_, [this, scope, execution, serial](const HarnessCredential *credential, Error access_error) mutable {
            release(scope);
            const auto pending = inference(execution);
            if (pending == inferences_.end() || pending->serial != serial) return;
            if (credential) {
                const bool compatible = credential->provider_kind == HARNESS_CREDENTIAL_OPENAI_COMPATIBLE;
                const auto custom_url = compatible ? provider_url(credential->base_url, "/responses", memory_)
                                                   : std::pmr::string(&memory_);
                const auto &url = compatible ? custom_url : endpoints_.responses;
                if (!url.empty()) {
                    if (const auto started = start(url, std::move(pending->request),
                            compatible ? credential->bearer : credential->access_token, "Content-Type: application/json",
                            execution, http_limit, HttpMode::api, credential->ca_pem,
                            compatible ? "https" : endpoints_.protocol)) {
                        pending->easy = *started;
                        pending->openai_compatible = compatible;
                        pending->started = Clock::now();
                        return;
                    }
                }
                access_error = provider_busy();
            }
            Result result(memory_);
            result.error = std::move(access_error);
            finish(execution, std::move(result));
        }});
    }});
}

void Provider::Impl::drain(CURL *easy, std::uint64_t serial) {
    auto found = active_.find(easy);
    const auto execution = found->second.execution;
    auto slot = inference(execution);
    if (slot == inferences_.end() || slot->easy != easy) return;
    if (auto delta = std::exchange(found->second.sse->preview, {}); delta && slot->preview) {
        if (!delta->bytes.empty()) {
            auto notify = std::move(slot->preview);
            notify({execution, slot->epoch, delta->bytes, delta->id, delta->action});
            found = active_.find(easy);
            if (fault_ || found == active_.end() || found->second.serial != serial) return;
            slot = inference(execution);
            if (slot == inferences_.end() || slot->easy != easy) return;
            slot->preview = std::move(notify);
        }
    }
    if (!found->second.completion) return;
    auto node = detach(easy);
    if (!node) return;
    auto &request = node->mapped();
    auto &terminal = request.sse->terminal;
    Result result(memory_);
    if (terminal && terminal->error.kind != Failure::KIND_UNSPECIFIED) result = std::move(*terminal);
    else if (auto error = transport_failure(request, *request.completion, json_pool_)) result.error = std::move(*error);
    else if (terminal) result = std::move(*terminal);
    else if (request.compact) result = compact_response(json_pool_, arguments_, request.body, request.retry, memory_);
    else result.error = failure(Failure::PROVIDER, "The provider stream ended without a completed response.");
    finish(execution, std::move(result));
}

void Provider::Impl::finish(std::uint64_t execution, Result result) {
    auto pending = inference(execution);
    if (pending == inferences_.end()) return;
    auto slot = std::move(*pending);
    if (pending != inferences_.end() - 1) *pending = std::move(inferences_.back());
    inferences_.pop_back(); // A completion may immediately reuse the same execution ID.
    if (result.error.kind == Failure::KIND_UNSPECIFIED) {
        result.openai_compatible = slot.openai_compatible;
        result.usage.duration_ms = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - slot.started).count();
        result.model = std::move(slot.model);
    }
    slot.complete(std::move(result));
}
} // namespace harness
