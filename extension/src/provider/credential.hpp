#pragma once

#include "pg/credential.h"

#include <memory>
#include <memory_resource>

namespace harness {
struct CleanCredential {
    std::pmr::memory_resource *memory = nullptr;

    void operator()(HarnessCredential *material) const noexcept {
        harness_credential_cleanse(material);
        std::pmr::polymorphic_allocator<HarnessCredential>(memory).delete_object(material);
    }
};
using OwnedCredential = std::unique_ptr<HarnessCredential, CleanCredential>;
inline OwnedCredential copy_credential(const HarnessCredential &value, std::pmr::memory_resource &memory) {
    auto *material = std::pmr::polymorphic_allocator<HarnessCredential>(&memory).new_object<HarnessCredential>(value);
    return OwnedCredential(material, CleanCredential{&memory});
}
} // namespace harness
