#pragma once

#include <memory>

namespace harness {
template <auto Release>
struct HandleDeleter {
    template <class T>
    void operator()(T *handle) const noexcept { Release(handle); }
};

template <class T, auto Release>
using OwnedHandle = std::unique_ptr<T, HandleDeleter<Release>>;
} // namespace harness
