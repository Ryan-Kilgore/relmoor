#pragma once

#include "harness.pb.h"
#include "wire/preface.hpp"

#include <utility>
#include <vector>

namespace harness::wire::validation {
std::string_view bytes(const Id &id) noexcept;
bool request_id(std::string_view id) noexcept;
Id id_of(std::string_view text) noexcept;
bool hello(const relmoor::wire::Hello &m) noexcept;

// Keep only validated negotiation claims. Hello and Welcome share this
// storage: before authorization it holds the offer, afterwards the selection.
class Negotiated {
public:
    explicit Negotiated(std::pmr::memory_resource *memory) : primitives_(memory) {}
    void offer(const relmoor::wire::Hello &);
    void select(const relmoor::wire::Welcome &);
    bool accepts(const relmoor::wire::Welcome &) const noexcept;
    bool matches(const relmoor::wire::Welcome &) const noexcept;
    bool scope(const relmoor::wire::ToolDispatch &) const noexcept;
    bool advertises(const relmoor::wire::Primitive &) const noexcept;
    const Id &binding() const noexcept { return binding_; }
    unsigned roles() const noexcept { return roles_; }
    std::uint64_t capabilities() const noexcept { return capabilities_; }
    const relmoor::wire::ServerLimits &limits() const noexcept { return limits_; }

private:
    struct Entry {
        std::array<char, max_action> action;
        unsigned size, version;
        relmoor::wire::RoutingClass route;
        auto key() const noexcept { return std::pair(std::string_view(action.data(), size), version); }
    };
    template<class Message> void store(const Message &);
    Id binding_{}, instance_{}, owner_{}, workspace_{}, runner_{}, observer_{};
    std::uint64_t binding_version_ = 0, capabilities_ = 0, incarnation_ = 0, observer_version_ = 0;
    unsigned roles_ = 0;
    relmoor::wire::ServerLimits limits_;
    std::pmr::vector<Entry> primitives_;
};

bool request_fields(const relmoor::wire::ControlRequest &r);
bool attempt_matches(const relmoor::wire::AttemptRef &r, const Attempt &a) noexcept;
bool summary(const relmoor::wire::SessionSummary &s) noexcept;
bool reply_fields(const relmoor::wire::ControlReply &r);
relmoor::wire::ControlReply::BodyCase response_to(relmoor::wire::ControlRequest::BodyCase request) noexcept;
bool dispatch_fields(const relmoor::wire::ToolDispatch &d, const Negotiated &scope, bool verify_digest);
bool expects_settlement(const relmoor::wire::ToolCompletion &) noexcept;
inline bool expects_settlement(const relmoor::wire::RunnerToolRecord &r) noexcept {
    return r.has_completion() && expects_settlement(r.completion());
}
bool disposition(const relmoor::wire::Disposition &d) noexcept;
bool event_fields(const relmoor::wire::DurableEvent &, std::size_t framed) noexcept;
} // namespace harness::wire::validation
