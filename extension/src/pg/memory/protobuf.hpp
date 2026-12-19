#pragma once

#include "pg/memory/arena.hpp"
#include <google/protobuf/arena.h>

#include <array>
#include <cassert>
#include <cstdlib>

namespace harness::wire {

// Protobuf's block hooks lack a user pointer. Install the owning context
// only while an actor constructs or uses its scratch messages.
class PgProtoBlocks {
public:
    explicit PgProtoBlocks(PgBumpResource &resource) noexcept
        : previous_(std::exchange(current_, &resource)) {}
    ~PgProtoBlocks() { current_ = previous_; }
    PgProtoBlocks(const PgProtoBlocks &) = delete;
    PgProtoBlocks &operator=(const PgProtoBlocks &) = delete;

    static google::protobuf::ArenaOptions options(std::span<char> slab) noexcept
    {
        google::protobuf::ArenaOptions result;
        result.initial_block = slab.data();
        result.initial_block_size = slab.size();
        result.block_alloc = [](std::size_t size) {
            if (!current_) std::abort();
            return current_->allocate(size, alignof(std::max_align_t));
        };
        result.block_dealloc = [](void *, std::size_t) {};
        return result;
    }

private:
    inline static thread_local PgBumpResource *current_ = nullptr;
    PgBumpResource *previous_;
};

template<class Message, std::size_t Count = 1, std::size_t ResetBytes = 4 * 1024 * 1024>
class PgProtoScratch {
public:
    explicit PgProtoScratch(PgBumpResource &owner, const char *name)
        : overflow_(name, owner.context()),
          arena_(PgProtoBlocks::options(owner.buffer<char>(16 * 1024)))
    {}

    std::size_t retained_bytes() const noexcept { return arena_.SpaceAllocated(); }

    // Reset only at a message or batch boundary, after callers have released
    // every view into the prior operation. Arena cleanup destroys strings.
    void begin()
    {
        if (arena_.SpaceAllocated() < ResetBytes) return;
        arena_.Reset();
        overflow_.reset();
        messages_.fill(nullptr);
    }

    template<class Use>
    decltype(auto) use(std::size_t index, Use &&apply)
    {
        PgProtoBlocks blocks(overflow_);
        auto *&message = messages_[index];
        if (!message) message = google::protobuf::Arena::CreateMessage<Message>(&arena_);
        return std::forward<Use>(apply)(*message);
    }

private:
    PgBumpResource overflow_;
    google::protobuf::Arena arena_;
    std::array<Message *, Count> messages_{};
};

} // namespace harness::wire
