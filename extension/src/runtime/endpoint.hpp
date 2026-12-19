#pragma once

#include "pg/channel.h"

#include <cstdio>
#include <stdexcept>
#include <type_traits>
#include <utility>

namespace harness::wire {
// Callbacks can only borrow the diagnostic buffer during a worker entry point.
class WorkerCall {
public:
    WorkerCall(char *buffer, std::size_t capacity)
        : buffer_(buffer), capacity_(capacity), previous_(std::exchange(active_, this)) {
        if (capacity_) buffer_[0] = 0;
    }
    ~WorkerCall() { active_ = previous_; }
    WorkerCall(const WorkerCall &) = delete;
    static void fail(const char *message) noexcept {
        if (active_ && !active_->failed_) {
            active_->failed_ = true;
            std::snprintf(active_->buffer_, active_->capacity_, "%s", message);
        }
    }
    static bool failed() noexcept { return active_ && active_->failed_; }
    static void check() {
        if (failed()) throw std::runtime_error(active_->capacity_ ? active_->buffer_ : "Worker endpoint failed");
    }

private:
    char *buffer_;
    std::size_t capacity_;
    WorkerCall *previous_;
    bool failed_ = false;
    static inline thread_local WorkerCall *active_ = nullptr;
};

template<class Operation, class... Args>
auto callback_on_worker(unsigned index, Operation operation, Args&&... args)
{
    using Result = std::invoke_result_t<Operation, Args...>;
    const auto unavailable = []() -> Result {
        if constexpr (std::is_same_v<Result, int>) return HARNESS_SPLIT_ERROR;
        else return Result();
    };
    if (WorkerCall::failed()) return unavailable();
    const int previous = harness_split_select_worker(static_cast<int>(index));
    if (previous < 0) {
        WorkerCall::fail("Invalid DB worker channel");
        return unavailable();
    }
    struct Restore {
        int previous;
        ~Restore() {
            if (harness_split_select_worker(previous) < 0) WorkerCall::fail("Cannot restore DB worker channel");
        }
    };
    if constexpr (std::is_void_v<Result>) {
        Restore restore{previous};
        operation(std::forward<Args>(args)...);
    } else {
        auto result = [&] {
            Restore restore{previous};
            return operation(std::forward<Args>(args)...);
        }();
        return WorkerCall::failed() ? unavailable() : result;
    }
}

template<class Operation, class... Args>
auto on_worker(unsigned index, Operation operation, Args&&... args)
{
    if constexpr (std::is_void_v<std::invoke_result_t<Operation, Args...>>) {
        callback_on_worker(index, operation, std::forward<Args>(args)...);
        WorkerCall::check();
    } else {
        auto result = callback_on_worker(index, operation, std::forward<Args>(args)...);
        WorkerCall::check();
        return result;
    }
}
} // namespace harness::wire
