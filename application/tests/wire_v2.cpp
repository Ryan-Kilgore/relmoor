#include "digest_stream.hpp"
#include "wire/proof.hpp"
#include "session/attachments.hpp"
#include "wire/lanes.hpp"
#include "wire/validation.hpp"
#include "wire/auth.hpp"
#include "util/json.hpp"
#include "harness.pb.h"
#include "relmoor/cursor.hpp"
#include "relmoor/runner.hpp"

#include <openssl/evp.h>

#include <algorithm>
#include <cstdio>
#include <fstream>
#include <iterator>
#include <limits>
#include <memory>
#include <stdexcept>
#include <vector>

namespace w = harness::wire;
namespace j = harness::json;
namespace proto = relmoor::wire;

namespace {
void check(bool pass, std::string_view why)
{
    if (!pass) throw std::runtime_error(std::string(why));
}

std::string unhex(std::string_view input)
{
    std::string bytes;
    check(input.size() % 2 == 0, "odd hex length");
    bytes.reserve(input.size() / 2);
    for (std::size_t i = 0; i < input.size(); i += 2) {
        unsigned byte = 0;
        const auto [end, rc] = std::from_chars(input.data() + i, input.data() + i + 2, byte, 16);
        check(rc == std::errc{} && end == input.data() + i + 2, "invalid hex");
        bytes.push_back(static_cast<char>(byte));
    }
    return bytes;
}

std::span<const std::uint8_t> u8(std::string_view s)
{
    return {reinterpret_cast<const std::uint8_t *>(s.data()), s.size()};
}

std::string_view octets(std::span<const std::uint8_t> s)
{
    return {reinterpret_cast<const char *>(s.data()), s.size()};
}

template <std::size_t N>
std::array<std::uint8_t, N> fixed(std::string_view hex)
{
    const auto bytes = unhex(hex);
    check(bytes.size() == N, "fixed-width field");
    std::array<std::uint8_t, N> result;
    std::ranges::copy(u8(bytes), result.begin());
    return result;
}

w::Digest sha(std::string_view input)
{
    w::Digest digest;
    unsigned size;
    check(EVP_Digest(input.data(), input.size(), digest.data(), &size, EVP_sha256(), nullptr) == 1 &&
          size == digest.size(), "hash test input");
    return digest;
}

w::Primitive primitive(j::Value value)
{
    return {j::text(value, "action"), j::integer<std::uint32_t>(value, "version").value()};
}

void proof(j::Value golden, std::span<const std::uint8_t> statement, std::uint8_t seed_byte)
{
    const auto statement_bytes = unhex(j::text(golden, "statement_hex"));
    check(octets(statement) == statement_bytes, "canonical statement differs from independent vector");
    const auto pk = fixed<32>(j::text(golden, "public_key_hex"));
    const auto expected = fixed<64>(j::text(golden, "signature_hex"));
    w::Digest seed;
    seed.fill(seed_byte);
    using Key = std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)>;
    const Key priv(EVP_PKEY_new_raw_private_key_ex(nullptr, "ED25519", nullptr, seed.data(), seed.size()), EVP_PKEY_free);
    const Key pub(EVP_PKEY_new_raw_public_key_ex(nullptr, "ED25519", nullptr, pk.data(), pk.size()), EVP_PKEY_free);
    w::Signature signed_bytes;
    check(priv && pub && w::sign(*priv, statement, signed_bytes) && signed_bytes == expected &&
          w::verify(*pub, statement, expected), "Ed25519 differs from independent signature");
    for (std::size_t i = 0; i < statement.size(); ++i) {
        auto changed = statement_bytes;
        changed[i] ^= 1;
        check(!w::verify(*pub, u8(changed), expected), "proof did not bind every canonical byte");
    }
}

void sdk_runner(j::Value vec, j::Value row, const w::Join &join)
{
    using namespace relmoor;
    struct Journal {
        std::string action;
        SavedRunnerResult saved;
        bool intended = false, complete = false;
        unsigned pins = 0;
    } stored{};
    const RunnerJournal journal{
        .context = &stored,
        .persist_intent = [](void *opaque, const RunnerInvocation &work) noexcept {
            auto &s = *static_cast<Journal *>(opaque);
            if (s.intended) return s.saved.intent.address == work.intent.address ? RunnerInsert::exact : RunnerInsert::conflict;
            s.intended = true;
            s.saved.intent = work.intent;
            s.action = work.intent.primitive.action;
            s.saved.intent.primitive.action = s.action;
            return RunnerInsert::inserted;
        },
        .persist_result = [](void *opaque, const RunnerIntent &work, std::span<const RunnerChunk> chunks,
                             const proto::ToolCompletion &completion) noexcept {
            auto &s = *static_cast<Journal *>(opaque);
            if (!s.intended || s.complete || s.saved.intent.address != work.address) return false;
            s.saved.chunks = chunks; // Test fixture storage outlives both contexts.
            s.saved.completion = completion;
            return s.complete = true;
        },
        .pin_result = [](void *opaque, const w::Attempt &) noexcept -> const SavedRunnerResult * {
            auto &s = *static_cast<Journal *>(opaque);
            if (!s.complete) return nullptr;
            ++s.pins;
            return &s.saved;
        },
        .release_result = [](void *opaque, const SavedRunnerResult *) noexcept { --static_cast<Journal *>(opaque)->pins; },
    };
    const RunnerIdentity authority{join.owner, join.workspace, join.runner_binding, join.runner, join.observer,
        join.binding_version, join.runner_incarnation, join.observer_key_version};
    w::Digest seed{};
    const std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)> key(
        EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, nullptr, seed.data(), seed.size()), EVP_PKEY_free);
    check(bool(key), "SDK runner vector key");
    Runner runner(authority, *key, journal);
    proto::Welcome welcome;
    welcome.mutable_binding_id()->assign(octets(authority.binding));
    welcome.set_instance_id(std::string(16, 'i'));
    welcome.mutable_owner_id()->assign(octets(authority.owner)); welcome.mutable_workspace_id()->assign(octets(authority.workspace));
    welcome.mutable_runner_id()->assign(octets(authority.runner)); welcome.mutable_observer_id()->assign(octets(authority.observer));
    welcome.set_binding_version(authority.binding_version); welcome.set_runner_incarnation(authority.runner_incarnation);
    welcome.set_observer_key_version(authority.observer_key_version); welcome.set_roles(2);
    welcome.mutable_limits()->set_max_frame_bytes(w::max_body);
    welcome.mutable_limits()->set_max_chunk_bytes(w::max_chunk);
    proto::ToolDispatch dispatch;
    auto &primitive = *dispatch.mutable_primitive();
    primitive.mutable_action()->assign(join.primitive.action);
    primitive.set_version(join.primitive.version);
    primitive.set_routing_class(proto::EXTERNAL_RUNNER);
    *welcome.add_primitives() = primitive;
    dispatch.mutable_arguments_json()->assign(j::text(row, "arguments_json"));
    dispatch.mutable_arguments_sha256()->assign(octets(join.arguments));
    if (join.snapshot) dispatch.mutable_snapshot_sha256()->assign(octets(*join.snapshot));
    dispatch.set_owner_id(welcome.owner_id()); dispatch.set_workspace_id(welcome.workspace_id());
    dispatch.set_runner_binding_id(welcome.binding_id()); dispatch.set_runner_binding_version(welcome.binding_version());
    dispatch.set_runner_id(welcome.runner_id()); dispatch.set_runner_incarnation(welcome.runner_incarnation());
    dispatch.set_observer_id(welcome.observer_id()); dispatch.set_observer_key_version(welcome.observer_key_version());
    RunnerPermit permit, duplicate;
    const RunnerOffer offer{join.address, w::ToolMode::dispatch, &dispatch};
    const RunnerOffer reconcile{join.address, w::ToolMode::reconcile};
    const RunnerApproval approval{nullptr, [](void *, const RunnerInvocation &) noexcept { return true; }};
    dispatch.set_observer_key_version(welcome.observer_key_version() + 1);
    check(runner.begin(welcome, offer, approval, permit) == RunnerResult::invalid && !stored.intended,
          "changed binding cannot insert intent");
    dispatch.set_observer_key_version(welcome.observer_key_version());
    check(runner.begin(welcome, offer, approval, permit) == RunnerResult::ready &&
          runner.begin(welcome, offer, approval, duplicate) == RunnerResult::duplicate &&
          permit.matches(join.address) && !duplicate.matches(join.address), "exact durable intent issues one effect permit");
    RunnerReply reply;
    check(runner.reconcile(welcome, reconcile, reply) == RunnerResult::unresolved && !reply.size(),
          "intent without a committed result is not evidence");
    std::vector<std::string> data;
    std::vector<RunnerChunk> chunks;
    for (auto c : j::Array{j::member(row, "chunks")}) data.push_back(unhex(j::text(c, "data_hex")));
    unsigned i = 0;
    for (auto c : j::Array{j::member(row, "chunks")})
        chunks.push_back({j::integer<unsigned>(c, "sequence").value(),
                          static_cast<proto::Channel>(j::integer<unsigned>(c, "channel").value()), u8(data[i++])});
    const auto &d = join.disposition;
    const RunnerDisposition disposition{static_cast<proto::Outcome>(d.outcome), d.exit_code, d.signal, d.truncated, d.detail};
    check(runner.complete(permit, chunks, disposition, join.address.nonce, reply) == RunnerResult::ready &&
          !permit.matches(join.address), "terminal journal publication consumes the permit");
    proto::RunnerToolRecord first, retry;
    check(reply.make_record(reply.size() - 1, first) &&
          first.completion().signature() == unhex(j::text(vec, "signature_hex")) &&
          first.completion().chunk_sha256() == octets(join.chunk), "SDK signer matches frozen proof bytes");
    for (std::size_t i = 0; i < chunks.size(); ++i) {
        const auto *piece = reply.chunk(i + 1);
        check(piece && piece->sequence == chunks[i].sequence && piece->channel == chunks[i].channel &&
              std::ranges::equal(piece->bytes, chunks[i].bytes) && !reply.make_record(i + 1, retry),
              "journal exposes binary chunks in order, without a protobuf arm");
    }
    check(!reply.chunk(0) && !reply.chunk(reply.size() - 1) && !reply.chunk(reply.size()),
          "receipt, completion and end are not raw chunks");
    // An exact-size completion is legal. One byte less must leave both the
    // journal and the single-use effect permit available to the caller.
    const auto completion_body = 1 + first.completion().ByteSizeLong();
    for (unsigned shortfall : {0u, 1u}) {
        Journal limited_store{};
        auto limited_journal = journal;
        limited_journal.context = &limited_store;
        auto limited_welcome = welcome;
        limited_welcome.mutable_limits()->set_max_frame_bytes(completion_body - shortfall);
        Runner limited(authority, *key, limited_journal);
        RunnerPermit active;
        RunnerReply limited_reply;
        check(limited.begin(limited_welcome, offer, approval, active) == RunnerResult::ready,
              "frame-limit fixture acquires a permit");
        std::vector<std::uint8_t> payload(completion_body - 5, 'x'); // Raw header makes it one byte too large.
        const RunnerChunk oversized{1, proto::STDOUT, payload};
        check(limited.complete(active, {&oversized, 1}, disposition, join.address.nonce, limited_reply) ==
                  RunnerResult::invalid && active.matches(join.address) && !limited_store.complete && !limited_reply.size(),
              "chunk envelope exceeding frame limit leaves permit and journal intact");
        const auto result = limited.complete(active, chunks, disposition, join.address.nonce, limited_reply);
        check(shortfall ? result == RunnerResult::invalid && active.matches(join.address) && !limited_store.complete
                        : result == RunnerResult::ready && !active.matches(join.address) && limited_store.complete,
              "signed completion respects the exact encoded boundary");
    }
    Runner restarted(authority, *key, journal);
    check(restarted.reconcile(welcome, reconcile, reply) == RunnerResult::ready && stored.pins == 1 &&
          reply.make_record(reply.size() - 1, retry) &&
          retry.SerializeAsString() == first.SerializeAsString(), "lost ACK replays exact signed bytes");
    reply.reset();
    check(stored.pins == 0, "journal snapshot released once");
}

void digest_bounds()
{
    using relmoor::detail::DigestStream;
    std::unique_ptr<EVP_MD_CTX, decltype(&EVP_MD_CTX_free)> ctx(EVP_MD_CTX_new(), EVP_MD_CTX_free);
    std::array<std::uint8_t, 32> digest{};
    void *block = nullptr;
    int bytes = 0;
    check(ctx && EVP_DigestInit_ex(ctx.get(), EVP_sha256(), nullptr), "initialize test digest");
    DigestStream stream(ctx.get());
    check(stream.Next(&block, &bytes), "borrow digest buffer");
    stream.BackUp(bytes);
    check(stream.ByteCount() == 0 && stream.finish(0, digest), "empty digest after complete backup");
    check(!stream.Next(&block, &bytes) && !stream.finish(0, digest), "finalized stream cannot be reused");
    for (bool repeat : {false, true}) {
        DigestStream invalid(ctx.get());
        check(invalid.Next(&block, &bytes), "borrow for invalid backup");
        if (repeat) invalid.BackUp(0);
        invalid.BackUp(repeat ? 0 : bytes + 1);
        check(!invalid.finish(0, digest), "reject unmatched backup");
    }
    DigestStream invalid(ctx.get());
    check(!invalid.WriteAliasedRaw(nullptr, 1) && !invalid.Next(&block, &bytes), "reject missing aliased data");
}

void proofs(j::Value root)
{
    w::Statement statement;
    const auto pair_vector = j::member(root, "pairing");
    const auto p = j::member(pair_vector, "input");
    std::vector<w::Primitive> advertised;
    for (auto value : j::Array{j::member(p, "primitives")}) advertised.push_back(primitive(value));
    auto pairing = w::Pairing{fixed<32>(j::text(p, "exporter_hex")), fixed<16>(j::text(p, "binding_id")),
                              j::integer<std::uint64_t>(p, "binding_version").value(),
                              j::integer<std::uint32_t>(p, "roles").value(), fixed<16>(j::text(p, "instance_id")),
                              j::integer<std::uint64_t>(p, "capabilities").value(), advertised};
    proof(pair_vector, w::pairing_statement(pairing, statement), 1);

    proto::Hello hello;
    hello.set_binding_id(pairing.binding.data(), pairing.binding.size());
    hello.set_binding_version(pairing.version);
    hello.set_roles(pairing.roles);
    hello.set_instance_id(pairing.instance_id.data(), pairing.instance_id.size());
    hello.set_capabilities(pairing.capabilities);
    hello.set_pairing_proof(unhex(j::text(pair_vector, "signature_hex")));
    for (auto p : advertised) {
        auto *value = hello.add_primitives();
        value->set_action(p.action.data(), p.action.size());
        value->set_version(p.version);
        value->set_routing_class(proto::EXTERNAL_RUNNER);
    }
    proto::ServerLimits limits;
    limits.set_max_frame_bytes(w::max_body);
    limits.set_max_chunk_bytes(w::max_chunk);
    limits.set_max_attachments(12);
    limits.set_max_preview_bytes(4096);
    limits.set_max_active_associations(8);
    limits.set_max_draining_associations(8);
    limits.set_max_active_tool_exchanges(16);
    w::Id owner{}, workspace{}, runner{}, observer{};
    owner.fill(2); workspace.fill(3); runner.fill(5); observer.fill(6);
    w::BindingVerifier allowed{pairing.binding, owner, workspace, runner, observer, pairing.version, 4, 2, 3,
                                fixed<32>(j::text(pair_vector, "public_key_hex")), advertised};
    const auto welcome = w::authenticate(hello, pairing.exporter, allowed, limits, w::cap_datagram);
    check(welcome && welcome->roles() == 3 && welcome->owner_id() == octets(owner) &&
          welcome->workspace_id() == octets(workspace) && welcome->runner_id() == octets(runner) &&
          welcome->observer_id() == octets(observer) && welcome->capabilities() == w::cap_datagram &&
          welcome->instance_id() == octets(pairing.instance_id) &&
          welcome->primitives_size() == 1 && welcome->primitives(0).action() == advertised[0].action &&
          welcome->limits().max_frame_bytes() == w::max_body, "Welcome was not scoped to registered authority");
    const auto lanes = j::member(root, "lanes");
    for (bool request : {true, false}) {
        const auto golden = unhex(j::text(lanes, request ? "hello_hex" : "welcome_hex"));
        std::size_t length = 0, used = 0;
        check(w::read_length(golden, length, used, true) == w::Parse::complete && length + used == golden.size(),
              "pairing frame has an exact length");
        const auto typed = w::read_typed(std::string_view(golden).substr(used));
        check(typed && typed->opcode == 2 && typed->request_id == unhex(j::text(lanes, "request_id_hex")) &&
              typed->child == (request ? hello.SerializeAsString() : welcome->SerializeAsString()),
              "signed Hello or negotiated Welcome differs from independent selected-child record");
    }
    for (unsigned mutation = 0; mutation != 4; ++mutation) {
        auto bad = hello;
        if (mutation == 0) bad.mutable_instance_id()->front() ^= 1;
        if (mutation == 1) bad.set_instance_id(std::string(16, '\0'));
        if (mutation == 2) bad.set_capabilities(0);
        if (mutation == 3) bad.set_roles(1);
        check(!w::authenticate(bad, pairing.exporter, allowed, limits, w::cap_datagram),
              "unsigned instance, capabilities or role change acquired authority");
    }
    auto exporter = pairing.exporter;
    exporter.back() ^= 1;
    check(!w::authenticate(hello, exporter, allowed, limits, w::cap_datagram), "pairing replayed on a different exporter");
    auto reused = *welcome;
    auto *limit_storage = reused.mutable_limits();
    allowed.allowed = {};
    auto reduced_limits = limits;
    reduced_limits.set_max_chunk_bytes(1024);
    check(w::authenticate(hello, pairing.exporter, allowed, reduced_limits, 0, reused) &&
          reused.primitives().empty() && reused.mutable_limits() == limit_storage &&
          reused.limits().max_chunk_bytes() == 1024 && !reused.capabilities(),
          "reused Welcome retained stale authority, capability or limits");
    allowed.roles = 1;
    check(!w::authenticate(hello, pairing.exporter, allowed, limits, w::cap_datagram),
          "peer elevated client binding to runner");
    allowed.roles = 3;
    ++allowed.binding_version;
    check(!w::authenticate(hello, pairing.exporter, allowed, limits, w::cap_datagram), "stale binding version authorized");
    advertised.push_back(advertised.front());
    pairing.primitives = advertised;
    check(w::pairing_statement(pairing, statement).empty(), "pairing signed repeated primitive");

    for (auto vec : j::Array{j::member(root, "joins")}) {
        const auto row = j::member(vec, "input");
        auto id = [&](std::string_view key) { return fixed<16>(j::text(row, key)); };
        auto num = [&](std::string_view key) { return j::integer<std::uint64_t>(row, key).value(); };
        const auto arguments = sha(j::text(row, "arguments_json"));
        check(arguments == fixed<32>(j::text(vec, "arguments_sha256_hex")), "wrong argument byte digest");
        const auto snapshot = j::string(j::member(row, "snapshot_text"));
        w::Digest snapshot_digest, digest;
        if (snapshot) snapshot_digest = sha(*snapshot);
        w::ChunkHasher chunks;
        for (auto c : j::Array{j::member(row, "chunks")}) {
            const auto bytes = unhex(j::text(c, "data_hex"));
            check(chunks.add(j::integer<std::uint32_t>(c, "sequence").value(),
                             j::integer<std::uint32_t>(c, "channel").value(), u8(bytes)), "chunk hashing");
        }
        check(chunks.finish(digest) && digest == fixed<32>(j::text(vec, "chunk_sha256_hex")), "ordered chunk digest");
        const auto join = w::Join{{id("session_id"), num("execution_id"), num("operation_id"),
                                   num("attempt_id"), num("generation"), id("nonce")},
                                  id("owner_id"), id("workspace_id"), id("runner_binding_id"), id("runner_id"),
                                  id("observer_id"), num("runner_binding_version"), num("runner_incarnation"),
                                  num("observer_key_version"), primitive(j::member(row, "primitive")), arguments,
                                  digest, snapshot ? &snapshot_digest : nullptr,
                                  {static_cast<std::uint32_t>(num("outcome")), static_cast<std::uint32_t>(num("final_sequence")),
                                   j::integer<std::int32_t>(row, "exit_code"), j::integer<std::uint32_t>(row, "signal"),
                                   j::boolean(row, "truncated").value(), j::text(row, "detail")}};
        proof(vec, w::join_statement(join, statement), 0);
        sdk_runner(vec, row, join);
    }
    w::ChunkHasher gap;
    w::Digest ignored;
    check(!gap.add(2, 1, u8("x")) && !gap.finish(ignored), "out-of-order chunks produced a digest");
}

void framing(j::Value golden)
{
    std::array<char, 4> prefix;
    for (auto row : j::Array{j::member(golden, "record_lengths")}) {
        const auto bytes = unhex(j::text(row, "hex"));
        const auto n = j::integer<std::size_t>(row, "value");
        std::size_t used, actual;
        check(w::read_length(bytes, actual, used, true) == (n ? w::Parse::complete : w::Parse::invalid), "length validity");
        if (!n) continue;
        check(actual == *n && used == bytes.size() && w::write_length(*n, prefix) == used &&
              std::string_view(prefix.data(), used) == bytes, "canonical length bytes");
        for (std::size_t cut = 0; cut < used; ++cut) {
            const auto partial = std::span(bytes).first(cut);
            std::size_t unused;
            check(w::read_length(partial, actual, unused) == w::Parse::incomplete &&
                  w::read_length(partial, actual, unused, true) == w::Parse::invalid, "length truncated at FIN");
        }
    }
    std::array<char, w::max_preface> preface;
    for (auto row : j::Array{j::member(golden, "prefaces")}) {
        const auto bytes = unhex(j::text(row, "hex"));
        const auto good = !j::member(row, "fields").is_null();
        w::Preface value;
        std::size_t used;
        check(w::read_preface(bytes, value, used, true) == (good ? w::Parse::complete : w::Parse::invalid), "preface validity");
        if (!good) continue;
        check(used == bytes.size() && w::write_preface(value, preface) == used &&
              std::string_view(preface.data(), used) == bytes, "canonical preface bytes");
        for (std::size_t cut = 0; cut < used; ++cut) {
            const auto partial = std::span(bytes).first(cut);
            std::size_t unused;
            check(w::read_preface(partial, value, unused) == w::Parse::incomplete &&
                  w::read_preface(partial, value, unused, true) == w::Parse::invalid, "preface truncated at FIN");
        }
        const auto coordinate = [&](std::size_t offset, std::string_view scalar, bool accepted) {
            auto replaced = bytes;
            replaced.replace(offset, 8, scalar);
            w::Preface changed;
            check(w::read_preface(replaced, changed, used, true) == (accepted ? w::Parse::complete : w::Parse::invalid),
                  "preface ID/cursor range");
        };
        for (auto id : j::Array{j::member(golden, "coordinates")}) {
            const auto raw = unhex(j::text(id, "hex"));
            if (value.kind == w::StreamKind::tool)
                for (auto offset : {18, 26, 34, 42}) coordinate(offset, raw, j::boolean(id, "id").value());
        }
    }
    for (auto row : j::Array{j::member(golden, "records_at_fin")}) {
        const auto bytes = unhex(j::text(row, "hex"));
        std::span<const char> input(bytes);
        const auto wanted = j::member(row, "bodies");
        std::vector<std::string> records;
        w::Decoder reader;
        bool valid = true;
        while (!input.empty()) {
            const auto result = reader.read(input, w::max_body, true);
            if (result.result == w::Parse::complete) records.emplace_back(std::string_view(reader.take()));
            else { valid = false; break; }
        }
        check((valid && reader.at_boundary()) != wanted.is_null(), "partial/malformed record at FIN");
        if (!valid) continue;
        std::size_t i = 0;
        for (auto body : j::Array{wanted}) {
            check(i < records.size() && records[i++] == unhex(j::string(body).value()), "record boundary changed payload");
        }
        check(i == records.size(), "record count");
    }

    std::string body(w::max_body, 'x');
    body.back() = 'y';
    const auto prefix_size = w::write_length(body.size(), prefix);
    std::span<const char> input = std::span(prefix).first(prefix_size);
    w::Decoder reader;
    const auto no_bytes = reader.read(input, w::max_body - 1, true);
    check(no_bytes.result == w::Parse::blocked && !no_bytes.admitted && input.empty(), "oversubscribed body debit");
    input = std::span(body).first(1);
    const auto no_slot = reader.read(input, w::max_body, false);
    check(no_slot.result == w::Parse::blocked && !no_slot.admitted && input.size() == 1, "no record slot consumed body");
    check(reader.discard() == 0, "blocked record retained an admission");
    input = std::span(prefix).first(prefix_size);
    check(reader.read(input, w::max_body, true).admitted == w::max_body, "body reservation before first fragment");
    input = std::span(body).first(32000);
    check(reader.read(input, 0, false).result == w::Parse::incomplete && input.empty(), "partial admitted record progress");
    check(reader.discard() == w::max_body && reader.discard() == 0, "mid-record reset reservation retirement");
    input = std::span(prefix).first(prefix_size);
    check(reader.read(input, w::max_body, true).admitted == w::max_body, "reservation reusable after reset");
    for (std::size_t pos = 0; pos < body.size();) {
        const auto n = std::min<std::size_t>(32000, body.size() - pos);
        input = std::span(body).subspan(pos, n);
        pos += n;
        const auto next = reader.read(input, 0, false);
        check(!next.admitted && input.empty() && next.result == (pos == body.size() ? w::Parse::complete : w::Parse::incomplete),
              "maximum frame from multiple credit updates");
    }
    check(std::string_view(reader.take()) == body && reader.at_boundary() && reader.discard() == 0, "completed frame transfers charge once");
}

void attachment_book()
{
    struct TestReply { unsigned value; };
    using Book = w::AttachmentBook<TestReply>;
    using DurableCheck = Book::DurableCheck;
    Book book(1, 2, *std::pmr::new_delete_resource());
    w::Id request{}, session{}, attachment{};
    request[0] = 1; session[0] = 2; attachment[0] = 3;
    w::Digest digest{}, changed{};
    changed[0] = 1;
    const auto retry_is = [&](auto outcome, std::uint64_t peer, const w::Digest &key) {
        return std::holds_alternative<decltype(outcome)>(book.retry(peer, request, key));
    };

    check(book.connect(10) && book.connect(11) && retry_is(Book::Available{}, 10, digest),
          "association attachment budgets");
    check(!book.reserve(0, 10, request, digest, 4) && !book.reserve(1, 10, request, digest, 0) &&
          !book.reserve(1, 10, request, digest, 5), "only valid Session streams can be reserved");
    auto a = book.reserve(1, 10, request, digest, 4).value();
    check(retry_is(Book::PendingRetry{}, 10, digest) &&
          retry_is(Book::Changed{}, 10, changed) && retry_is(Book::Unavailable{}, 11, digest) &&
          book.find_stream(10, 4) == a && !book.has_bound_stream(10, 4) && book.can_publish(a, 4) &&
          !book.can_publish(a, 8) && book.prepare_durable(a, 1) == std::unexpected(DurableCheck::blocked),
          "pending attach coalescing, stream scope, changed key, and global capacity");
    const auto abandoned = book.close(a, false);
    const auto repeated = book.close(a, true);
    check(abandoned.stream == 4 && !abandoned.detach_escrow && abandoned.close_escrow && abandoned.park_stream &&
          !repeated.detach_escrow && !repeated.close_escrow && !repeated.park_stream &&
          retry_is(Book::Available{}, 10, digest), "pending abandon releases reservation and correlation once");

    a = book.reserve(1, 10, request, digest, 8).value();
    const auto max_time = std::numeric_limits<std::uint64_t>::max();
    check(!book.publish(a, {}, attachment, 5, 45, 100, {7}) &&
          !book.publish(a, session, {}, 5, 45, 100, {7}) &&
          !book.publish(a, session, attachment, w::signed_max + 1, 45, 100, {7}) &&
          !book.publish(a, session, attachment, 5, 0, 100, {7}) &&
          !book.publish(a, session, attachment, 5, 45, max_time - Book::binding_timeout_ns + 1, {7}),
          "invalid publication leaves the reservation pending");
    TestReply reply{7};
    check(book.publish(a, session, attachment, 5, 45, 100, reply) && !book.can_publish(a, 8) &&
          book.has_bound_stream(10, 8) && !book.preview_stream(a, 5), "publication binds the stream before enabling preview");
    reply.value = 8;
    const auto retained = [&] {
        const auto result = book.retry(10, request, digest);
        const auto *attached = std::get_if<Book::AttachedRetry>(&result);
        return attached && attached->address == a && attached->stream == 8 && attached->reply.value == 7;
    };
    check(retained(), "provisional retry carries the original reply");

    const auto deadline = 100 + Book::binding_timeout_ns;
    check(book.next_deadline() == deadline, "provisional reply schedules its deadline");
    unsigned expired = 0;
    const auto count_expiry = [&](w::AttachmentAddress, Book::CloseEffect) noexcept { ++expired; };
    book.sweep_provisional(deadline - 1, [](auto, auto) noexcept { return std::optional{std::uint64_t{44}}; }, count_expiry);
    const auto next = book.prepare_durable(a, 6);
    check(next && next->stream == 8 && !book.preview_stream(a, 5) && expired == 0 &&
          book.record_sent(a, 6) && !book.record_sent(a, 6) && !book.record_sent(a, 8) &&
          book.prepare_durable(a, 8) == std::unexpected(DurableCheck::gap) &&
          book.validate_cursor(10, session, attachment, 8, 5) == std::pair{a, std::uint64_t{6}} &&
          !book.validate_cursor(10, session, attachment, 4, 6) &&
          !book.validate_cursor(10, session, attachment, 8, 7),
          "provisional replay advances one sequence at a time and cursor authority stays on its stream");
    book.sweep_provisional(deadline, [](auto, auto) noexcept { return std::optional{std::uint64_t{45}}; }, count_expiry);
    check(expired == 0 && !book.next_deadline() && retained() && book.preview_stream(a, 6) == 8 &&
          !book.preview_stream(a, 5), "ACK at the deadline activates preview and preserves the cached reply and frontier");

    const auto retired = book.close(a, false);
    check(retired.stream == 8 && retired.detach_escrow && !retired.close_escrow && retired.park_stream &&
          book.has_bound_stream(10, 8) && book.find_stream(10, 8) == a &&
          !book.validate_cursor(10, session, attachment, 8, 6) && !book.preview_stream(a, 6) &&
          book.prepare_durable(a, 7) == std::unexpected(DurableCheck::retired) && !book.record_sent(a, 7) &&
          !book.reserve(1, 11, request, digest, 4) && retry_is(Book::Detached{}, 10, digest),
          "active retirement tombstones the retry and holds admission until stream terminal");
    const auto still_closing = book.close(a, false);
    const auto terminal = book.close(a, true);
    check(!still_closing.detach_escrow && !still_closing.close_escrow && !still_closing.park_stream &&
          terminal.stream == 8 && !terminal.detach_escrow && terminal.close_escrow && !terminal.park_stream &&
          !book.find_stream(10, 8), "closing releases escrow once at terminal");

    const auto b = book.reserve(2, 11, request, digest, 4).value();
    check(!book.can_publish(a, 4) && !book.close(a, true).close_escrow && book.can_publish(b, 4),
          "late A traffic cannot address replacement B");
    bool pending_closed = false;
    book.disconnect(11, [&](w::AttachmentAddress closed) noexcept {
        pending_closed = closed == b && book.can_publish(b, 4) && book.in_use() == 1;
    });
    check(pending_closed && !book.find_stream(11, 4) && retry_is(Book::Unavailable{}, 11, digest),
          "disconnect closes pending escrow before releasing the slot and the peer");

    for (unsigned i = 1; i < Book::correlations_per_peer; ++i) {
        request[1] = static_cast<std::uint8_t>(i);
        attachment[1] = request[1];
        const auto c = book.reserve(2, 10, request, digest, 8 + 4 * i).value();
        check(book.publish(c, session, attachment, 6, 50, 150, {7}), "publish a provisional attachment");
        if (i == 1) {
            check(!book.detach_stream(10, session, attachment, 8) &&
                  book.detach_stream(10, session, attachment, 12) == c && book.has_bound_stream(10, 12),
                  "explicit detach matches the stream and leaves it for the terminal reply");
        } else if (i == 2) {
            const auto closed = book.close(c, true);
            check(closed.stream == 16 && closed.detach_escrow && closed.close_escrow && !closed.park_stream,
                  "native terminal on a provisional stream detaches and closes escrow together");
            continue;
        } else {
            bool timed_out = false;
            book.sweep_provisional(150 + Book::binding_timeout_ns, [](auto, auto) noexcept {
                return std::optional<std::uint64_t>{};
            }, [&](w::AttachmentAddress address, Book::CloseEffect effect) noexcept {
                timed_out = address == c && effect.stream == 8 + 4 * i &&
                    effect.detach_escrow && !effect.close_escrow && effect.park_stream;
            });
            check(timed_out && !book.next_deadline() && retry_is(Book::Detached{}, 10, digest),
                  "incomplete binding expires and parks until native terminal");
        }
        check(book.close(c, true).close_escrow, "terminal returns the closing slot");
    }
    static_assert(Book::correlations_per_peer == 256);
    request[2] = 1;
    check(retry_is(Book::Unavailable{}, 10, digest), "bounded detached correlation history");
    request[2] = 0;
    check(retry_is(Book::Detached{}, 10, digest) && retry_is(Book::Changed{}, 10, changed),
          "cap preserves tombstone lookup and digest conflict precedence");

    Book multiple(2, 1, *std::pmr::new_delete_resource());
    check(multiple.connect(10), "connect another attachment book");
    const auto first = multiple.reserve(1, 10, request, digest, 4).value();
    request[2] = 1;
    const auto second = multiple.reserve(1, 10, request, digest, 8).value();
    check(multiple.publish(first, session, attachment, 5, 45, 100, {7}), "publish before disconnect");
    unsigned callbacks = 0, seen = 0;
    bool held = true;
    multiple.disconnect(10, [&](w::AttachmentAddress address) noexcept {
        held &= multiple.in_use() == 2 && multiple.find_stream(10, 4) == first &&
                multiple.find_stream(10, 8) == second &&
                std::holds_alternative<Book::PendingRetry>(multiple.retry(10, request, digest));
        ++callbacks;
        if (address == first) seen |= 1;
        if (address == second) seen |= 2;
    });
    check(held && callbacks == 2 && seen == 3 && multiple.in_use() == 0 && !multiple.next_deadline() &&
          multiple.connect(10) && std::holds_alternative<Book::Available>(multiple.retry(10, request, digest)),
          "all disconnect callbacks precede slot release and peer correlation cleanup");

    const auto failing = multiple.reserve(1, 10, request, digest, 4).value();
    check(multiple.publish(failing, session, attachment, 5, 45, 100, {7}), "publish before expiry callback failure");
    struct ExpiryFailure {};
    bool propagated = false;
    try {
        multiple.sweep_provisional(deadline, [](auto, auto) noexcept { return std::optional<std::uint64_t>{}; },
            [](w::AttachmentAddress, Book::CloseEffect) { throw ExpiryFailure{}; });
    } catch (const ExpiryFailure &) {
        propagated = true;
    }
    check(propagated && multiple.close(failing, true).close_escrow,
          "expiry callback failure propagates after the binding enters closing");
}

void protobuf(j::Value fixtures)
{
    for (auto row : j::Array{fixtures}) {
        auto it = j::Array{row}.begin();
        const auto type = j::string(*it).value();
        ++it; // TextFormat was independently checked by check_wire.py.
        ++it;
        const auto bytes = unhex(j::string(*it).value());
        const auto check_message = [&](auto message) {
            check(message.ParseFromString(bytes) && message.SerializeAsString() == bytes, "generated message changed golden wire bytes");
        };
        if (type == "ControlRequest") check_message(proto::ControlRequest{});
        else if (type == "ControlReply") check_message(proto::ControlReply{});
        else if (type == "DurableEvent") check_message(proto::DurableEvent{});
        else if (type == "ToolCancel") check_message(proto::ToolCancel{});
        else if (type == "SessionSummaryDelta") check_message(proto::SessionSummaryDelta{});
        else if (type == "ServerToolRecord") check_message(proto::ServerToolRecord{});
        else if (type == "RunnerToolRecord") check_message(proto::RunnerToolRecord{});
        else check(false, "unknown golden message type");
    }

    // Additive durable detail tag 20, while preserving the outer sequence.
    const auto bytes = unhex("08071009a2010100");
    proto::DurableEvent future;
    check(future.ParseFromString(bytes) && future.sequence() == 7 && future.execution_id() == 9 &&
          future.detail_case() == proto::DurableEvent::DETAIL_NOT_SET && future.SerializeAsString() == bytes,
          "unknown detail consumed the cursor or was stripped");
    using namespace std::chrono_literals;
    using Result = relmoor::Cursor::Result;
    relmoor::Cursor cursor(6);
    check(cursor.accept(future) == Result::next && cursor.accept(future) == Result::duplicate,
          "SDK delivers unknown event variants exactly once");
    auto changed = bytes;
    changed.back() ^= 1;
    check(future.ParseFromString(changed) && cursor.accept(future) == Result::conflict,
          "changed unknown variant cannot reuse a known cursor");
    future.set_sequence(9);
    check(cursor.accept(future) == Result::gap && cursor.delivered() == 7, "gap cannot advance cursor");
    for (unsigned i = 8; i <= 73; ++i) {
        future.set_sequence(i);
        check(cursor.accept(future) == Result::next, "bounded cursor advances in order");
    }
    future.ParseFromString(bytes);
    check(cursor.accept(future) == Result::conflict, "evicted retry is not guessed exact");
    relmoor::AckWindow ack;
    const relmoor::AckWindow::TimePoint now{};
    check(ack.begin(7) && !ack.due(8, now) && !ack.due(8, now + 15ms) && ack.due(8, now + 16ms),
          "one durable event reaches its timer deadline");
    check(ack.due(8, now + 16ms) && ack.sent(8, now + 16ms) && !ack.deadline() &&
          !ack.due(24, now + 17ms) && !ack.confirmed(7) && ack.confirmed(8) && ack.due(24, now + 17ms),
          "one ACK in flight; queue refusal and wrong receipt cannot lose a later watermark");
    check(ack.begin(24) && !ack.confirmed(8) && !ack.due(24, now + 100ms),
          "replacement attachment ignores stale acknowledgement");
}
void lane_vectors(j::Value lanes)
{
    const auto body = [](const std::string &encoded) {
        std::size_t n = 0, used = 0;
        check(w::read_length(encoded, n, used, true) == w::Parse::complete && n + used == encoded.size(),
              "lane vector does not contain precisely one reliable record");
        return std::string_view(encoded).substr(used);
    };
    const auto next = [](auto &i) { auto value = *i; ++i; return value; };
    const auto request_id = unhex(j::text(lanes, "request_id_hex"));
    for (auto row : j::Array{j::member(lanes, "typed")}) {
        auto i = j::Array{row}.begin();
        const auto lane = j::string(next(i)).value(), direction = j::string(next(i)).value();
        const auto opcode = j::integer<unsigned>(next(i)).value();
        ++i; // Concrete message name and TextFormat are checked independently in Python.
        ++i;
        const auto encoded = unhex(j::string(*i).value());
        const auto typed = w::read_typed(body(encoded));
        check(typed && typed->opcode == opcode && typed->request_id == request_id, "typed lane header");
        check(!w::read_typed(body(encoded).substr(0, 16)), "truncated correlation accepted");
        auto nil = std::string(body(encoded));
        nil.replace(1, 16, 16, '\0');
        check(!w::read_typed(nil), "zero correlation accepted");
        if (direction == "request") {
            proto::ControlRequest request;
            check(w::parse_request(request, *typed) && request.body_case() == opcode &&
                  request.request_id() == request_id &&
                  w::request_lane(request) == (lane == "control" ? w::StreamKind::control :
                                               lane == "rpc" ? w::StreamKind::rpc : w::StreamKind::session) &&
                  w::request_child(request)->SerializeAsString() == typed->child, "wrong selected request child or lane");
            auto bad = *typed;
            bad.opcode = 0x7f;
            check(!w::parse_request(request, bad), "unknown request opcode selected a child");
            auto trailing = std::string(typed->child) + '\0';
            bad = *typed;
            bad.child = trailing;
            check(!w::parse_request(request, bad), "trailing child data accepted");
            check(w::parse_request(request, *typed) && w::request_child(request)->SerializeAsString() == typed->child,
                  "child parser did not recover after malformed input");
        } else {
            proto::ControlReply reply;
            check(w::parse_reply(reply, *typed) && reply.body_case() == opcode &&
                  reply.request_id() == request_id && w::reply_child(reply)->SerializeAsString() == typed->child,
                  "wrong selected reply child");
        }
    }
    for (auto row : j::Array{j::member(lanes, "updates")}) {
        auto i = j::Array{row}.begin();
        const auto lane = j::string(next(i)).value();
        ++i;
        ++i;
        const auto encoded = unhex(j::string(*i).value());
        const auto payload = body(encoded);
        check(static_cast<unsigned char>(payload.front()) == w::stream_update_opcode, "update opcode");
        if (lane == "session") {
            proto::DurableEvent event;
            check(w::parse_child(event, payload.substr(1)) && w::validation::event_fields(event, encoded.size()) &&
                  event.sequence() == 1 && event.user_text().text() == "x", "durable child");
        } else {
            proto::SessionSummaryDelta update;
            check(w::parse_child(update, payload.substr(1)) && update.removed() &&
                  w::validation::summary(update.summary()) && update.summary().latest_sequence() == 2, "watch child");
        }
    }
    const auto future = unhex(j::text(lanes, "unknown_durable_detail_hex"));
    proto::DurableEvent event;
    relmoor::Cursor cursor(1);
    check(static_cast<unsigned char>(body(future)[0]) == w::stream_update_opcode &&
          w::parse_child(event, body(future).substr(1)) && w::validation::event_fields(event, future.size()) &&
          event.detail_case() == proto::DurableEvent::DETAIL_NOT_SET && cursor.accept(event) == relmoor::Cursor::Result::next &&
          cursor.delivered() == 2, "valid unknown durable detail did not advance exactly once");

    for (auto row : j::Array{j::member(lanes, "probes")}) {
        auto i = j::Array{row}.begin();
        const bool pong = j::string(next(i)).value() == "pong", datagram = j::string(next(i)).value() == "datagram";
        const auto nonce = j::integer<std::uint64_t>(next(i)).value();
        const auto encoded = unhex(j::string(*i).value());
        const auto payload = datagram ? std::string_view(encoded) : body(encoded);
        std::array<char, 16> output;
        const auto n = w::write_probe(nonce, pong, datagram, output);
        check(std::string_view(output.data(), n) == payload &&
              w::read_probe(payload, !pong, datagram) == nonce && !w::read_probe(payload, pong, datagram) &&
              !w::read_probe(payload.substr(1), !pong, datagram), "probe format, direction or nonce");
        auto wrong = std::string(payload);
        if (datagram) wrong[1] = 1;
        else std::fill(wrong.begin() + 1, wrong.end(), '\0');
        check(!w::read_probe(wrong, !pong, datagram), "noncanonical probe accepted");
    }
    for (auto row : j::Array{j::member(lanes, "previews")}) {
        auto i = j::Array{row}.begin();
        w::PreviewFragment expected{};
        expected.stream = j::integer<std::int64_t>(next(i)).value();
        expected.execution = j::integer<std::uint64_t>(next(i)).value();
        expected.epoch = j::integer<std::uint32_t>(next(i)).value();
        expected.sequence = j::integer<std::uint64_t>(next(i)).value();
        expected.as_of = j::integer<std::uint64_t>(next(i)).value();
        expected.fields.call_id = j::string(next(i)).value();
        expected.fields.action = j::string(next(i)).value();
        expected.fields.text = j::string(next(i)).value();
        const auto encoded = unhex(j::string(*i).value());
        std::array<char, w::max_datagram> output;
        const auto n = w::write_preview(expected, output);
        const auto actual = w::read_preview(encoded);
        check(std::string_view(output.data(), n) == encoded && actual && actual->stream == expected.stream &&
              actual->execution == expected.execution && actual->epoch == expected.epoch &&
              actual->sequence == expected.sequence && actual->as_of == expected.as_of &&
              actual->fields.call_id == expected.fields.call_id && actual->fields.action == expected.fields.action &&
              actual->fields.text == expected.fields.text, "preview coordinates or borrowed fields");
        auto wrong = encoded;
        wrong[11] |= 2;
        check(!w::read_preview(wrong), "server/uni stream ID accepted in a preview");
        wrong = encoded;
        wrong.back() = '\0';
        check(!w::read_preview(wrong), "NUL in preview payload accepted");
        expected.fields = {.text = {}};
        const std::string max(w::max_datagram - 44, 'x');
        expected.fields.text = max;
        check(w::write_preview(expected, output) == output.size() && w::read_preview(output),
              "exact maximum preview rejected");
        check(!w::read_preview(std::string(output.data(), output.size()) + 'x'), "overlength preview accepted");
    }
    for (auto row : j::Array{j::member(lanes, "chunks")}) {
        auto i = j::Array{row}.begin();
        const auto sequence = j::integer<std::uint32_t>(next(i)).value();
        const auto channel = j::integer<std::uint8_t>(next(i)).value();
        const auto bytes = unhex(j::string(next(i)).value()), encoded = unhex(j::string(*i).value());
        const auto payload = body(encoded);
        std::array<char, 6> header;
        const auto chunk = w::read_raw_chunk(payload, bytes.size());
        check(chunk && chunk->sequence == sequence && chunk->channel == channel &&
              std::string_view(chunk->bytes.data(), chunk->bytes.size()) == bytes &&
              w::write_raw_chunk_header(sequence, channel, header) &&
              std::string_view(header.data(), header.size()) == payload.substr(0, 6) &&
              !w::read_raw_chunk(payload, bytes.size() - 1), "binary chunk format or its negotiated size bound");
    }
}
} // namespace

int main(int argc, char **argv)
{
    try {
        check(argc == 2, "usage: harness-wire-test VECTORS.json");
        std::ifstream file(argv[1]);
        check(file.good(), "cannot open v2 vectors");
        const std::string text((std::istreambuf_iterator<char>(file)), std::istreambuf_iterator<char>());
        // The fixture deliberately includes rejected JSON text as strings,
        // including decoded NUL. Don't apply the product input profile here.
        const std::unique_ptr<yyjson_doc, decltype(&yyjson_doc_free)> doc(
            yyjson_read(text.data(), text.size(), YYJSON_READ_NUMBER_AS_RAW), yyjson_doc_free);
        const j::Value root{yyjson_doc_get_root(doc.get())};
        check(root.is_object(), "invalid golden vectors");
        digest_bounds();
        proofs(root);
        framing(j::member(root, "framing"));
        attachment_book();
        protobuf(j::member(root, "protobuf"));
        lane_vectors(j::member(root, "lanes"));
        std::puts("PASS: lane vectors, credit retirement, SDK cursor/ACK, and frozen SDK runner join vectors");
    } catch (const std::exception &error) {
        std::fprintf(stderr, "v2 conformance: %s\n", error.what());
        return 1;
    }
}
