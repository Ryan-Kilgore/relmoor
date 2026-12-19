#pragma once

#include "relmoor/backend.hpp"
#include "wire/preface.hpp"

#include <openssl/evp.h>
#include <openssl/rand.h>
#include <poll.h>

#include <algorithm>
#include <array>
#include <cerrno>
#include <chrono>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <span>
#include <stdexcept>
#include <thread>
#include <utility>

namespace bench_v2 {
namespace events = relmoor::events;

struct Disconnected : std::runtime_error { using std::runtime_error::runtime_error; };

// Benchmarks require a continuous association and a known outcome.
inline void check_connection(const relmoor::Notice &notice)
{
    std::visit([](const auto &event) {
        using E = std::remove_cvref_t<decltype(event)>;
        if constexpr (std::is_same_v<E, events::Offline>) throw Disconnected(std::string(event.detail));
        if constexpr (std::is_same_v<E, events::ProtocolError> ||
                      std::is_same_v<E, events::UnknownReceipt>)
            throw std::runtime_error(std::string(event.detail));
    }, notice);
}
using relmoor::Backend, relmoor::Notice, relmoor::Id,
    relmoor::Clock, relmoor::Submit, relmoor::Callback, relmoor::StreamId;
namespace wire = harness::wire;
namespace v2 = relmoor::wire;
using Key = std::unique_ptr<EVP_PKEY, decltype(&EVP_PKEY_free)>;

// Fixture-only schedule; the first offer of each burst is the wake-up sample.
class PingBurst {
    static constexpr unsigned size = 16;
    Clock::time_point first_{}, last_{};
    unsigned next_ = 0;

public:
    void restart() noexcept { next_ = 0; } // A barrier ends the current burst, not its drain interval.
    void wait() const {
        using namespace std::chrono_literals;
        if (!next_ && last_ != Clock::time_point{})
            std::this_thread::sleep_until(std::max(first_ + 40ms, last_ + 32ms));
    }
    bool offered(Clock::time_point now) noexcept {
        const bool wake = next_ == 0;
        if (wake) first_ = now;
        last_ = now;
        next_ = (next_ + 1) % size;
        return wake;
    }
};

inline Id coordinate(unsigned marker, unsigned index) noexcept {
    Id id{};
    id.front() = static_cast<std::uint8_t>(marker);
    for (unsigned k = 0; k < 4; ++k) id[12 + k] = static_cast<std::uint8_t>(index >> (24 - 8 * k));
    return id;
}
inline std::string bytes(const Id &id) { return {reinterpret_cast<const char *>(id.data()), id.size()}; }
inline std::string uuid(std::string_view bytes) {
    if (bytes.size() != 16) throw std::runtime_error("invalid v2 fixture UUID length");
    constexpr char hex[] = "0123456789abcdef";
    std::string out;
    out.reserve(36);
    for (unsigned k = 0; k < bytes.size(); ++k) {
        if (k == 4 || k == 6 || k == 8 || k == 10) out += '-';
        const auto b = static_cast<unsigned char>(bytes[k]);
        out += hex[b >> 4];
        out += hex[b & 15];
    }
    return out;
}
inline Key key(const char *path, unsigned index = 0, bool observer = false) {
    std::ifstream input(path, std::ios::binary);
    std::array<unsigned char, 37> material;
    if (!input.read(reinterpret_cast<char *>(material.data()), 32) || input.peek() != std::char_traits<char>::eof())
        throw std::runtime_error("expected a raw 32-byte v2 fixture pairing seed");
    material[32] = observer ? 'O' : 'P';
    for (unsigned k = 0; k < 4; ++k) material[33 + k] = static_cast<unsigned char>(index >> (24 - 8 * k));
    wire::Digest seed;
    std::size_t size;
    if (!EVP_Q_digest(nullptr, "SHA256", nullptr, material.data(), material.size(), seed.data(), &size) || size != seed.size())
        throw std::runtime_error("derive v2 fixture key");
    Key result{EVP_PKEY_new_raw_private_key(EVP_PKEY_ED25519, nullptr, seed.data(), seed.size()), EVP_PKEY_free};
    if (!result) throw std::runtime_error("load v2 fixture key");
    return result;
}
inline relmoor::Config config(const char *host, unsigned port, const char *ca, unsigned index = 0,
        unsigned roles = 1, std::vector<v2::Primitive> primitives = {}, bool automatic_ack = true) {
    if (port == 0 || port > 65535) throw std::runtime_error("invalid v2 fixture endpoint");
    relmoor::Config cfg{.host = host, .ca_file = ca, .port = static_cast<std::uint16_t>(port), .binding = coordinate(0x42, index),
            .binding_version = 1, .roles = roles, .primitives = std::move(primitives), .automatic_cursor_ack = automatic_ack};
    if (const char *value = std::getenv("HARNESS_BENCH_RELIABLE_PING"); value && std::strcmp(value, "1") == 0)
        cfg.datagram_ping = false;
    return cfg;
}
inline std::string request_id() {
    Id id;
    do {
        if (RAND_bytes(id.data(), id.size()) != 1) throw std::runtime_error("generate v2 fixture request ID");
    } while (id == Id{});
    return bytes(id);
}

template<class Ready>
bool drive(std::span<Backend *const> peers, Clock::time_point end, Ready ready) {
    std::array<pollfd, 32> fds;
    if (peers.empty() || peers.size() > fds.size()) throw std::runtime_error("invalid v2 fixture endpoint count");
    while (!ready()) {
        for (auto *peer : peers) peer->pump();
        if (ready()) return true;
        const auto now = Clock::now();
        if (now >= end) return false;
        auto wake = end;
        for (unsigned j = 0; j < peers.size(); ++j) {
            fds[j] = {peers[j]->event_fd(), POLLIN, 0};
            if (const auto expiry = peers[j]->deadline()) wake = std::min(wake, *expiry);
        }
        const auto interval = std::chrono::ceil<std::chrono::milliseconds>(std::max(wake - now, Clock::duration::zero()));
        const int timeout = static_cast<int>(std::min<std::int64_t>(interval.count(), INT32_MAX));
        if (poll(fds.data(), peers.size(), timeout) < 0 && errno != EINTR) throw std::runtime_error("poll v2 fixture endpoints");
    }
    return true;
}
} // namespace bench_v2
