#include "wire/preface.hpp"

#include "wire/bytes.hpp"

#include <algorithm>
#include <cassert>
#include <cstring>
#include <utility>

namespace harness::wire {
namespace {
using detail::octet, detail::read_be, detail::write_be;

constexpr std::string_view control_preface{"\0HL\1", 4};

std::size_t preface_size(StreamKind kind) noexcept
{
    switch (kind) {
    case StreamKind::control: return 4;
    case StreamKind::session: return 1;
    case StreamKind::tool: return 66;
    case StreamKind::rpc: return 1;
    }
    return 0;
}

bool valid_attempt(const Attempt &a) noexcept
{
    return valid_id(a.execution) && valid_id(a.operation) && valid_id(a.attempt) && valid_id(a.generation);
}
} // namespace

bool valid_id(std::uint64_t value) noexcept { return value && value <= signed_max; }

Parse read_preface(std::span<const char> bytes, Preface &out, std::size_t &used, bool fin) noexcept
{
    used = 0;
    if (bytes.empty()) return fin ? Parse::invalid : Parse::incomplete;
    const auto kind = static_cast<StreamKind>(octet(bytes[0]));
    const auto size = preface_size(kind);
    if (!size) return Parse::invalid;
    if (kind == StreamKind::control) {
        const auto prefix = std::min(bytes.size(), control_preface.size());
        if (std::memcmp(bytes.data(), control_preface.data(), prefix) != 0) return Parse::invalid;
    }
    if (bytes.size() < size) return fin ? Parse::invalid : Parse::incomplete;
    Preface p;
    p.kind = kind;
    const char *b = bytes.data();
    switch (kind) {
    case StreamKind::control: case StreamKind::session: case StreamKind::rpc: break;
    case StreamKind::tool:
        if (octet(b[1]) > 1) return Parse::invalid;
        p.mode = static_cast<ToolMode>(octet(b[1]));
        std::memcpy(p.attempt.session.data(), b + 2, 16);
        p.attempt.execution = read_be(b + 18, 8);
        p.attempt.operation = read_be(b + 26, 8);
        p.attempt.attempt = read_be(b + 34, 8);
        p.attempt.generation = read_be(b + 42, 8);
        if (!valid_attempt(p.attempt)) return Parse::invalid;
        std::memcpy(p.attempt.nonce.data(), b + 50, 16);
        break;
    }
    out = p;
    used = size;
    return Parse::complete;
}

std::size_t write_preface(const Preface &p, std::span<char, max_preface> out) noexcept
{
    const auto size = preface_size(p.kind);
    if (!size) return 0;
    char *b = out.data();
    switch (p.kind) {
    case StreamKind::control:
        std::memcpy(b, control_preface.data(), control_preface.size());
        return size;
    case StreamKind::session: case StreamKind::rpc: break;
    case StreamKind::tool:
        if (static_cast<unsigned>(p.mode) > 1 || !valid_attempt(p.attempt)) return 0;
        b[1] = static_cast<char>(p.mode);
        std::memcpy(b + 2, p.attempt.session.data(), 16);
        write_be(b + 18, 8, p.attempt.execution);
        write_be(b + 26, 8, p.attempt.operation);
        write_be(b + 34, 8, p.attempt.attempt);
        write_be(b + 42, 8, p.attempt.generation);
        std::memcpy(b + 50, p.attempt.nonce.data(), 16);
        break;
    }
    b[0] = static_cast<char>(p.kind);
    return size;
}

std::size_t write_length(std::size_t n, std::span<char, 4> out) noexcept
{
    if (!n || n > max_body) return 0;
    write_be(out.data(), out.size(), n);
    return 4;
}

Parse read_length(std::span<const char> bytes, std::size_t &value, std::size_t &used, bool fin) noexcept
{
    used = 0;
    if (bytes.size() < 4) return fin ? Parse::invalid : Parse::incomplete;
    const auto n = read_be(bytes.data(), 4);
    if (!n || n > max_body) return Parse::invalid;
    value = static_cast<std::size_t>(n);
    used = 4;
    return Parse::complete;
}

ReadRecord Decoder::read(std::span<const char> &bytes, std::size_t byte_room, bool slot_room, std::size_t max)
{
    assert(!complete());
    if (!expected_) {
        std::span<const char> prefix;
        if (!prefix_size_ && bytes.size() >= prefix_.size()) {
            prefix = bytes.first(prefix_.size());
            prefix_size_ = prefix_.size();
            bytes = bytes.subspan(prefix_.size());
        } else {
            const auto copy = std::min(prefix_.size() - prefix_size_, bytes.size());
            if (!copy) return {Parse::incomplete};
            std::memcpy(prefix_.data() + prefix_size_, bytes.data(), copy);
            prefix_size_ += static_cast<unsigned>(copy);
            bytes = bytes.subspan(copy);
            if (prefix_size_ < prefix_.size()) return {Parse::incomplete};
            prefix = prefix_;
        }
        std::size_t used;
        const auto parsed = read_length(prefix, expected_, used);
        if (parsed != Parse::complete) return {parsed};
    }
    if (expected_ > max) return {Parse::invalid};
    std::size_t admitted = 0;
    if (!admitted_) {
        if (!slot_room || expected_ > byte_room) return {Parse::blocked};
        admitted_ = true;
        admitted = expected_;
    }
    if (!filled_ && bytes.size() >= expected_) {
        borrowed_ = {bytes.data(), expected_};
        filled_ = expected_;
        bytes = bytes.subspan(expected_);
        return {Parse::complete, admitted};
    }
    const auto copy = std::min(expected_ - filled_, bytes.size());
    if (copy) {
        if (!filled_) body_.reserve(expected_);
        body_.append(bytes.data(), copy);
        filled_ += copy;
        bytes = bytes.subspan(copy);
    }
    return {complete() ? Parse::complete : Parse::incomplete, admitted};
}

void Decoder::clear() noexcept
{
    prefix_size_ = 0;
    expected_ = filled_ = 0;
    admitted_ = false;
    borrowed_ = {};
}

std::string_view Decoder::view() const noexcept
{
    assert(complete());
    return borrowed_.empty() ? std::string_view(body_) : borrowed_;
}

std::pmr::string Decoder::take()
{
    assert(complete());
    if (!borrowed_.empty()) body_.assign(borrowed_);
    clear();
    return std::exchange(body_, std::pmr::string(body_.get_allocator()));
}

std::size_t Decoder::discard() noexcept
{
    const auto released = admitted_ ? expected_ : 0;
    std::pmr::string(body_.get_allocator()).swap(body_);
    clear();
    return released;
}
} // namespace harness::wire
