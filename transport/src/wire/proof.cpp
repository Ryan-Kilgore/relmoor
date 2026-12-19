#include "wire/proof.hpp"
#include "wire/bytes.hpp"

#include <openssl/evp.h>

#include <algorithm>
#include <cstring>
#include <utility>

namespace harness::wire {
namespace {
using detail::write_be;

bool valid_attempt(const Attempt &a) noexcept
{
    return valid_id(a.execution) && valid_id(a.operation) && valid_id(a.attempt) && valid_id(a.generation);
}

bool valid_primitive(Primitive p) noexcept
{
    return p.version && !p.action.empty() && p.action.size() <= max_action &&
           std::ranges::all_of(p.action, [](unsigned char c) { return c > 0 && c < 128; });
}

struct StatementWriter {
    Statement &out;
    std::size_t used = 0;
    bool ok = true;

    void bytes(const void *data, std::size_t size) noexcept
    {
        if (!ok || size > out.size() - used) { ok = false; return; }
        if (size) std::memcpy(out.data() + used, data, size);
        used += size;
    }
    template <std::size_t N>
    void bytes(const std::array<std::uint8_t, N> &data) noexcept { bytes(data.data(), N); }
    void scalar(std::uint64_t n, unsigned width) noexcept
    {
        if (!ok || width > out.size() - used) { ok = false; return; }
        write_be(reinterpret_cast<char *>(out.data() + used), width, n);
        used += width;
    }
    void text(std::string_view text) noexcept { scalar(text.size(), 4); bytes(text.data(), text.size()); }
    void primitive(Primitive p) noexcept { text(p.action); scalar(p.version, 4); }
    std::span<const std::uint8_t> finish() const noexcept { return std::span(out).first(ok ? used : 0); }
};
} // namespace

std::span<const std::uint8_t> pairing_statement(const Pairing &p, Statement &out) noexcept
{
    if (!valid_id(p.version) || !p.roles || p.roles > 3 || p.instance_id == Id{} ||
        p.primitives.size() > max_primitives) return {};
    StatementWriter w{out};
    constexpr char domain[] = "harness-lanes-pair/1";
    w.bytes(domain, sizeof(domain));
    w.bytes(p.exporter);
    w.bytes(p.binding);
    w.scalar(p.version, 8);
    w.scalar(p.roles, 4);
    w.bytes(p.instance_id);
    w.scalar(p.capabilities, 8);
    w.scalar(p.primitives.size(), 2);
    Primitive prior{};
    for (auto primitive : p.primitives) {
        if (!valid_primitive(primitive) || primitive.action < prior.action ||
            (primitive.action == prior.action && primitive.version <= prior.version)) return {};
        w.primitive(primitive);
        prior = primitive;
    }
    return w.finish();
}

std::span<const std::uint8_t> join_statement(const Join &j, Statement &out) noexcept
{
    const auto &d = j.disposition;
    if (!valid_attempt(j.address) || !valid_id(j.binding_version) || !valid_id(j.runner_incarnation) ||
        !valid_id(j.observer_key_version) || !valid_primitive(j.primitive) ||
        !d.outcome || d.outcome > 5 || d.detail.size() > 4096 || !detail::valid_utf8(d.detail)) return {};
    StatementWriter w{out};
    constexpr char domain[] = "core3-tool-join/v2";
    w.bytes(domain, sizeof(domain));
    w.bytes(j.address.session);
    w.scalar(j.address.execution, 8);
    w.scalar(j.address.operation, 8);
    w.scalar(j.address.attempt, 8);
    w.scalar(j.address.generation, 8);
    w.bytes(j.address.nonce);
    w.bytes(j.owner);
    w.bytes(j.workspace);
    w.bytes(j.runner_binding);
    w.scalar(j.binding_version, 8);
    w.bytes(j.runner);
    w.scalar(j.runner_incarnation, 8);
    w.bytes(j.observer);
    w.scalar(j.observer_key_version, 8);
    w.primitive(j.primitive);
    w.bytes(j.arguments);
    w.scalar(j.snapshot != nullptr, 1);
    if (j.snapshot) w.bytes(*j.snapshot);
    w.bytes(j.chunk);
    w.scalar(d.outcome, 4);
    w.scalar(d.final_sequence, 4);
    w.scalar(d.exit_code.has_value(), 1);
    if (d.exit_code) w.scalar(static_cast<std::uint32_t>(*d.exit_code), 4);
    w.scalar(d.signal.has_value(), 1);
    if (d.signal) w.scalar(*d.signal, 4);
    w.scalar(d.truncated, 1);
    w.text(d.detail);
    return w.finish();
}

ChunkHasher::ChunkHasher() noexcept
    : ctx_(EVP_MD_CTX_new()), live_(ctx_ && EVP_DigestInit_ex(ctx_.get(), EVP_sha256(), nullptr) == 1) {}

ChunkHasher::~ChunkHasher() = default;

bool ChunkHasher::add(std::uint32_t sequence, std::uint32_t channel, std::span<const std::uint8_t> bytes) noexcept
{
    if (!live_ || sequence != sequence_ + 1 || (channel != 1 && channel != 2) ||
        bytes.empty() || bytes.size() > max_chunk - bytes_) {
        live_ = false;
        return false;
    }
    char prefix[12];
    write_be(prefix, 4, sequence);
    write_be(prefix + 4, 4, channel);
    write_be(prefix + 8, 4, bytes.size());
    live_ = EVP_DigestUpdate(ctx_.get(), prefix, sizeof(prefix)) == 1 &&
            EVP_DigestUpdate(ctx_.get(), bytes.data(), bytes.size()) == 1;
    sequence_ = sequence;
    bytes_ += bytes.size();
    return live_;
}

bool ChunkHasher::finish(Digest &digest) noexcept
{
    unsigned size = 0;
    return std::exchange(live_, false) && EVP_DigestFinal_ex(ctx_.get(), digest.data(), &size) == 1 &&
           size == digest.size();
}

bool sign(EVP_PKEY &key, std::span<const std::uint8_t> statement, Signature &signature) noexcept
{
    if (statement.empty() || !EVP_PKEY_is_a(&key, "ED25519")) return false;
    OwnedHandle<EVP_MD_CTX, EVP_MD_CTX_free> ctx(EVP_MD_CTX_new());
    if (!ctx) return false;
    std::size_t size = signature.size();
    const bool ok = EVP_DigestSignInit(ctx.get(), nullptr, nullptr, nullptr, &key) == 1 &&
                    EVP_DigestSign(ctx.get(), signature.data(), &size, statement.data(), statement.size()) == 1 &&
                    size == signature.size();
    return ok;
}

bool verify(EVP_PKEY &key, std::span<const std::uint8_t> statement, const Signature &signature) noexcept
{
    if (statement.empty() || !EVP_PKEY_is_a(&key, "ED25519")) return false;
    OwnedHandle<EVP_MD_CTX, EVP_MD_CTX_free> ctx(EVP_MD_CTX_new());
    if (!ctx) return false;
    const bool ok = EVP_DigestVerifyInit(ctx.get(), nullptr, nullptr, nullptr, &key) == 1 &&
                    EVP_DigestVerify(ctx.get(), signature.data(), signature.size(), statement.data(), statement.size()) == 1;
    return ok;
}
} // namespace harness::wire
