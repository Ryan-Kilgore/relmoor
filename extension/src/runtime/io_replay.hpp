#pragma once

#include "runtime/io.hpp"
#include "pg/channel.h"

namespace harness::wire {

bool same_route(const HarnessSplitRoute &, const HarnessSplitRoute &) noexcept;

struct DeferredReply {
    std::variant<relmoor::wire::ControlReply, CursorAckReply, SessionCommandReply, ToolReply> body;
    std::optional<AttachmentAddress> attachment{};
    bool replayed_open = false;
    Id end_watch{};
};

struct ReplayEscrow {
    AttachmentAddress local;
    Id session{};
    HarnessSplitRoute route;
    unsigned worker = 0;
    bool reset = false;

    bool deliver(Io &, const HarnessSplitReplayView &, std::span<char> preview_scratch);
};

} // namespace harness::wire
