#pragma once

#include <cstdlib>
#include <functional>
#include <memory_resource>
#include <type_traits>
#include <utility>

namespace harness {

template<class Signature>
class PmrCallback;

template<class... Args>
class PmrCallback<void(Args...)> {
public:
    PmrCallback() noexcept = default;

    template<class F>
        requires std::is_invocable_r_v<void, std::decay_t<F> &, Args...>
    PmrCallback(std::pmr::memory_resource &memory, F &&function)
        : object_(std::pmr::polymorphic_allocator<>(&memory).template new_object<std::decay_t<F>>(
              std::forward<F>(function))),
          memory_(&memory), operations_(&operations<std::decay_t<F>>) {}

    ~PmrCallback() { reset(); }
    PmrCallback(PmrCallback &&other) noexcept
        : object_(std::exchange(other.object_, nullptr)), memory_(other.memory_), operations_(other.operations_) {}
    PmrCallback &operator=(PmrCallback &&other) noexcept
    {
        if (this != &other) {
            reset();
            object_ = std::exchange(other.object_, nullptr);
            memory_ = other.memory_;
            operations_ = other.operations_;
        }
        return *this;
    }

    explicit operator bool() const noexcept { return object_ != nullptr; }
    void operator()(Args... args) const
    {
        if (!object_) std::abort();
        operations_->invoke(object_, std::forward<Args>(args)...);
    }

private:
    struct Operations {
        void (*invoke)(void *, Args &&...);
        void (*destroy)(void *, std::pmr::memory_resource *) noexcept;
    };

    template<class F>
    static constexpr Operations operations{
        [](void *object, Args &&...args) { std::invoke(*static_cast<F *>(object), std::forward<Args>(args)...); },
        [](void *object, std::pmr::memory_resource *memory) noexcept {
            std::pmr::polymorphic_allocator<>(memory).delete_object(static_cast<F *>(object));
        }
    };

    void reset() noexcept
    {
        if (auto *object = std::exchange(object_, nullptr)) operations_->destroy(object, memory_);
    }

    void *object_ = nullptr;
    std::pmr::memory_resource *memory_ = nullptr;
    const Operations *operations_ = nullptr;
};

} // namespace harness
