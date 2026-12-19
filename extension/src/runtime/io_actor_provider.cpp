#include "runtime/io_actor_state.hpp"

namespace harness::wire {
using namespace io_actor_detail;

namespace {
bool same_key(const HarnessSplitCredential &a, const HarnessSplitCredential &b) noexcept
{
    return a.generation == b.generation && a.version == b.version && a.token == b.token &&
        std::memcmp(a.owner, b.owner, sizeof(a.owner)) == 0 &&
        std::memcmp(a.credential, b.credential, sizeof(a.credential)) == 0;
}
}

Provider::Scope IoActor::State::provider_scope(const HarnessBinding &b) noexcept
{
    return {copy_id(b.owner), copy_id(b.credential_id)};
}

void IoActor::State::provider_reply(unsigned worker, const HarnessSplitRoute &route, relmoor::wire::ControlReply reply)
{
    auto *p = routed_peer(worker, route);
    if (!p || current(*p, HARNESS_SPLIT_CLIENT) == BindingStatus::revoked) return;
    provider_output = true;
    defer_reply(*p, {std::move(reply)});
}

void IoActor::State::preview(ProviderAddress address, const Provider::PreviewDelta &delta)
{
    auto *inf = inference(address);
    if (!inf || !worker_online((*inf)->address.worker) || delta.execution != address.execution ||
        delta.epoch != address.epoch || !valid_id(delta.execution) || !delta.epoch) return;
    const auto size = write_preview_fields({delta.bytes, delta.call_id, delta.action}, preview_scratch);
    if (!size) return;
    const HarnessSplitPart body{preview_scratch.data(), size};
    for (auto &e : attachments) {
        if (!e.route.slot || e.reset || e.worker >= worker_count || e.route.generation != workers[e.worker].generation) continue;
        if (e.session != (*inf)->session) continue;
        auto route = e.route;
        route.sequence = address.execution; // Internal descriptor identity, not an event cursor.
        HarnessSplitFrontier frontier;
        if (!on_worker(e.worker, harness_split_frontier_active, &route, address.execution, address.epoch, &frontier)) continue;
        if (on_worker(e.worker, harness_split_preview_send, &route, &frontier, &body, 1) == HARNESS_SPLIT_ERROR) invalid_ipc();
    }
}

std::optional<IoActor::State::Inference> *IoActor::State::inference(ProviderAddress address) noexcept
{
    for (auto &i : inferences) if (i && i->address == address) return &i;
    return nullptr;
}

void IoActor::State::finish(ProviderAddress address, Provider::Result result)
{
    auto *slot = inference(address);
    if (!slot || (*slot)->result || !worker_online((*slot)->address.worker)) return;
    auto &i = **slot;
    auto &meta = i.meta;
    const auto &usage = result.usage;
    meta.failure_kind = result.error.kind;
    meta.openai_compatible = result.openai_compatible;
    meta.has_calls = !result.calls.empty();
    meta.usage = {usage.input_tokens, usage.output_tokens, usage.cached_input_tokens,
                  usage.reasoning_tokens, usage.duration_ms};
    if (!result.model.empty() && result.model.size() <= sizeof(meta.model)) {
        meta.model_size = result.model.size();
        std::memcpy(meta.model, result.model.data(), meta.model_size);
    }
    std::string_view detail = result.error.detail;
    if (result.output.size() > HARNESS_SPLIT_OUTPUT_MAX || result.display_text.size() > HARNESS_SPLIT_DISPLAY_MAX) {
        meta.failure_kind = relmoor::wire::Failure::PROVIDER;
        detail = "Provider result exceeded the output limit.";
    }
    if (detail.size() > sizeof(meta.detail)) detail = "Provider returned an oversized error detail.";
    if (meta.failure_kind && detail.empty()) detail = "Provider request failed.";
    meta.detail_size = detail.size();
    if (!detail.empty()) std::memcpy(meta.detail, detail.data(), detail.size());
    if (meta.failure_kind) {
        meta.has_calls = false;
        i.result.emplace(provider_memory);
    } else i.result.emplace(std::move(result.output), std::move(result.display_text));
}

bool IoActor::State::flush_results()
{
    bool more = false;
    unsigned available = 0;
    for (unsigned w = 0; w < worker_count; ++w)
        if (worker_online(w)) available |= 1u << w;
    // Keep the exact bytes until the remote worker consumes its mailbox.
    // No other mailbox can be published there before we observe consumption.
    for (auto &slot : inferences) {
        if (!slot || !slot->delivery) continue;
        auto &i = *slot;
        auto &delivery = *i.delivery;
        if (!delivery.consumed) {
            const int status = on_worker(delivery.worker, harness_split_result_pending, delivery.generation);
            if (status == HARNESS_SPLIT_OK) {
                available &= ~(1u << delivery.worker);
                continue;
            }
            if (status == HARNESS_SPLIT_ERROR) invalid_ipc();
            if (status == HARNESS_SPLIT_GONE) {
                i.delivery.reset();
                continue;
            }
            delivery.consumed = true;
            i.result.emplace(provider_memory);
        }
        if (!worker_online(i.address.worker)) continue;
        HarnessSplitRoute route{};
        route.generation = i.address.generation;
        route.sequence = i.address.execution;
        const auto receipt = header(i.meta.epoch);
        const auto rc = on_worker(i.address.worker, harness_split_send, HARNESS_SPLIT_RESULT, &route, &receipt, 1, true);
        if (rc == HARNESS_SPLIT_WAIT) continue;
        if (rc == HARNESS_SPLIT_ERROR) invalid_ipc();
        slot.reset();
        more = true;
    }

    // Fill each available mailbox at most once in this pass. Rotate
    // past each publication so a newly completed low slot cannot overtake a waiter.
    const auto first = result_cursor;
    for (std::size_t offset = 0; available && offset < inferences.size(); ++offset) {
        const auto index = (first + offset) % inferences.size();
        auto &slot = inferences[index];
        if (!slot || !slot->result || slot->delivery) continue;
        auto &i = *slot;
        if (!worker_online(i.address.worker)) continue;
        const unsigned origin = 1u << i.address.worker;
        // Favor workers with runner credit for this scope so DB can
        // fuse the first offer. Credit is a hint; DB still authorizes it.
        unsigned runners = 0;
        if (i.meta.has_calls && (available & ~origin)) {
            for (const auto &p : peers) {
                const auto &binding = p.authority.binding;
                if (p.native && !p.close && p.tool_credit &&
                    copy_id(binding.owner) == i.owner && copy_id(binding.workspace) == i.workspace)
                    runners |= 1u << p.worker;
            }
        }
        const auto send_to = [&](unsigned candidates) {
            if (!(available & candidates)) return false;
            for (unsigned n = 0; n < worker_count; ++n) {
                const unsigned w = (result_worker + n) % worker_count;
                const unsigned bit = 1u << w;
                if (!(available & candidates & bit)) continue;
                available &= ~bit;
                const auto gen = workers[w].generation;
                HarnessSplitRoute route{};
                route.generation = gen;
                route.sequence = i.address.execution;
                auto meta = i.meta;
                meta.forwarded = w != i.address.worker;
                const int rc = on_worker(w, harness_split_result_send, &route,
                    part(i.result->content), part(i.result->display), header(meta));
                if (rc == HARNESS_SPLIT_ERROR) invalid_ipc();
                if (rc != HARNESS_SPLIT_OK) continue;
                if (meta.forwarded) i.delivery = Inference::Delivery{w, gen};
                else slot.reset();
                result_worker = (w + 1) % worker_count;
                result_cursor = (index + 1) % inferences.size();
                return true;
            }
            return false;
        };
        more |= send_to(runners & origin) || send_to(runners) || send_to(origin) || send_to(~origin);
    }
    return more;
}

void IoActor::State::start(unsigned w, const HarnessSplitView &view)
{
    auto data = view.data;
    const auto job = take_header<Job>(data);
    const ProviderAddress address{view.route.generation, job.execution(), job.epoch(), w};
    if (!valid_id(address.execution) || !address.epoch || view.route.sequence != address.execution) invalid_ipc();
    if (job.kind() == WorkKind::cancel) {
        if (view.mailbox || data.size) invalid_ipc();
        if (auto *slot = inference(address)) {
            const bool pending = !(*slot)->result;
            slot->reset(); // Cancel may synchronously complete the old epoch.
            if (pending) provider->cancel(address.execution);
        }
        return;
    }
    if (job.kind() != WorkKind::infer || !view.mailbox) invalid_ipc();
    const auto intent = take_header<HarnessBeginIntent>(data);
    if (intent.disposition != HARNESS_BEGIN_INTENT || intent.execution != address.execution ||
        intent.epoch != address.epoch || intent.input_size > data.size || copy_id(intent.owner) == Id{}) invalid_ipc();
    const auto meta_bytes = data.size - intent.input_size;
    const auto *bytes = static_cast<const char *>(data.data);
    const auto slice = [&](HarnessSessionSlice s) -> std::string_view {
        if (s.offset > meta_bytes || s.size > meta_bytes - s.offset) invalid_ipc();
        return {bytes + s.offset, s.size};
    };
    const auto model = slice(intent.model), tools = slice(intent.tools), instructions = slice(intent.instructions);
    if (model.empty() || model.size() > HARNESS_MODEL_BYTES || meta_bytes > HARNESS_BEGIN_METADATA_BYTES ||
        std::ranges::any_of(inferences, [&](const auto &i) {
            // A forwarded tool result can commit and dispatch before
            // its receipt retires the completed provider epoch.
            return i && i->address.execution == address.execution &&
                (!i->result || i->address.epoch >= address.epoch);
        }))
        invalid_ipc();
    auto slot = std::ranges::find_if(inferences, [](const auto &i) { return !i; });
    if (slot == inferences.end()) invalid_ipc();
    auto &i = slot->emplace(Inference{.address = address, .session = copy_id(intent.session),
        .owner = copy_id(intent.owner), .workspace = copy_id(intent.workspace)});
    i.meta.epoch = address.epoch;
    i.meta.model_size = model.size();
    std::memcpy(i.meta.model, model.data(), model.size());
    const ResponsesView request{model, {bytes + meta_bytes, intent.input_size},
        tools.empty() ? std::nullopt : std::optional{tools}, instructions};
    provider->infer(address.execution, address.epoch, {copy_id(intent.owner), copy_id(intent.credential_id)}, request,
        Provider::Preview(provider_memory, [this, address](const Provider::PreviewDelta &delta) { preview(address, delta); }),
        Provider::Complete(provider_memory, [this, address](Provider::Result result) { finish(address, std::move(result)); }));
}

bool IoActor::State::drain_start(unsigned w, std::uint64_t flushed)
{
    bool more = false;
    for (unsigned n = 0; n < turn_limit; ++n) {
        HarnessSplitView view;
        if (on_worker(w, harness_split_peek, HARNESS_SPLIT_START, &view) != HARNESS_SPLIT_OK) break;
        if (!durable(view.commit_lsn, flushed)) break;
        if (worker_online(w) && view.route.generation == workers[w].generation) start(w, view);
        on_worker(w, harness_split_consume, HARNESS_SPLIT_START);
        more = true;
    }
    return more;
}

void IoActor::State::credential(Provider::Scope scope, OwnedCredential value, std::uint64_t version,
                Provider::LoadDone load, Provider::UpdateDone update)
{
    const auto abort = [&] {
        if (load) load(HARNESS_CREDENTIAL_ABORTED, nullptr);
        else update(HARNESS_CREDENTIAL_ABORTED, 0, nullptr);
    };
    if (!online() || scope.owner == Id{} || credential_token == std::numeric_limits<std::uint64_t>::max()) {
        abort();
        return;
    }
    auto slot = std::ranges::find_if(credentials, [](const auto &c) { return !c.key.token; });
    if (slot == credentials.end()) { abort(); return; }
    HarnessSplitCredential key{.generation = generation, .version = version, .token = ++credential_token,
                               .owner = {}, .credential = {}};
    std::memcpy(key.owner, scope.owner.data(), sizeof(key.owner));
    std::memcpy(key.credential, scope.credential_id.data(), sizeof(key.credential));
    const auto data = value ? header(*value) : HarnessSplitPart{};
    const auto rc = on_worker(0, harness_split_credential_send, &key, data);
    if (rc != HARNESS_SPLIT_OK && rc != HARNESS_SPLIT_WAIT) { abort(); return; }
    slot->key = key;
    slot->sent = rc == HARNESS_SPLIT_OK;
    slot->load = std::move(load);
    slot->update = std::move(update);
    slot->candidate = std::move(value);
}

bool IoActor::State::service_credentials()
{
    bool more = false;
    for (unsigned n = 0; n < HARNESS_SPLIT_CREDENTIALS; ++n) {
        HarnessSplitCredential key;
        HarnessSplitPart data;
        if (on_worker(0, harness_split_credential_peek, &key, &data) != HARNESS_SPLIT_OK) break;
        auto slot = std::ranges::find_if(credentials, [&](const auto &c) { return c.sent && same_key(c.key, key); });
        if (slot == credentials.end()) {
            on_worker(0, harness_split_credential_consume, &key);
            continue;
        }
        CredentialReplyHeader reply{0, HARNESS_CREDENTIAL_UNUSABLE};
        bool material = false;
        struct ScratchLease {
            HarnessCredential *value = nullptr;
            ~ScratchLease() { if (value) harness_credential_cleanse(value); }
        } secret;
        if (data.size >= sizeof(reply)) {
            reply = take_header<CredentialReplyHeader>(data);
            if (slot->load && reply.status == HARNESS_CREDENTIAL_OK && data.size == sizeof(credential_scratch)) {
                secret.value = &credential_scratch;
                std::memcpy(secret.value, data.data, data.size);
                const auto &c = *secret.value;
                material = reply.version && c.credential_version == reply.version &&
                    copy_id(c.credential_id) != Id{} && copy_id(key.owner) == copy_id(c.owner) &&
                    (copy_id(key.credential) == Id{} || copy_id(key.credential) == copy_id(c.credential_id));
            }
            if ((slot->load && reply.status == HARNESS_CREDENTIAL_OK && !material) ||
                (!material && data.size) || reply.status < HARNESS_CREDENTIAL_UNUSABLE ||
                reply.status > HARNESS_CREDENTIAL_INVALID ||
                (slot->update && reply.status == HARNESS_CREDENTIAL_OK && reply.version <= key.version))
                reply = {0, HARNESS_CREDENTIAL_UNUSABLE};
        }
        on_worker(0, harness_split_credential_consume, &key); // Free/cleanse before a callback submits a follow-up CAS.
        auto done = std::exchange(*slot, CredentialOp{});
        if (!online() || key.generation != generation) {
            reply = {0, HARNESS_CREDENTIAL_ABORTED};
            material = false;
        }
        if (done.load) done.load(reply.status, material ? secret.value : nullptr);
        else done.update(reply.status, reply.version, done.candidate.get());
        more = true;
    }
    for (auto &op : credentials) {
        if (!op.key.token || op.sent) continue;
        const auto data = op.candidate ? header(*op.candidate) : HarnessSplitPart{};
        const auto rc = on_worker(0, harness_split_credential_send, &op.key, data);
        if (rc == HARNESS_SPLIT_WAIT) continue;
        if (rc == HARNESS_SPLIT_OK) {
            op.sent = true;
        } else {
            auto done = std::exchange(op, CredentialOp{});
            done.candidate.reset();
            if (done.load) done.load(HARNESS_CREDENTIAL_ABORTED, nullptr);
            else done.update(HARNESS_CREDENTIAL_ABORTED, 0, nullptr);
        }
        more = true;
    }
    return more;
}

void IoActor::State::stop_provider()
{
    // No new mailbox work while retiring (even from inside a completion).
    for (auto &i : inferences) i.reset();
    for (auto &op : credentials) {
        if (!op.key.token) continue;
        auto done = std::exchange(op, CredentialOp{});
        if (done.sent) callback_on_worker(0, harness_split_credential_cancel, &done.key);
        if (WorkerCall::failed()) return;
        done.candidate.reset();
        try {
            if (done.load) done.load(HARNESS_CREDENTIAL_ABORTED, nullptr);
            else done.update(HARNESS_CREDENTIAL_ABORTED, 0, nullptr);
        } catch (...) {
            WorkerCall::fail("Credential cancellation callback failed");
            return;
        }
    }
    provider.reset();
}

void IoActor::State::open_provider()
{
    provider.emplace(reactor, Provider::Credentials{
        .context = this,
        .load = [](void *context, const Provider::Scope &scope, Provider::LoadDone done) {
            static_cast<State *>(context)->credential(scope, nullptr, 0, std::move(done), {});
        },
        .update = [](void *context, OwnedCredential value, std::uint64_t version, Provider::UpdateDone done) {
            const Provider::Scope scope{copy_id(value->owner), copy_id(value->credential_id)};
            static_cast<State *>(context)->credential(scope, std::move(value), version, {}, std::move(done));
        },
    }, provider_memory);
}

} // namespace harness::wire
