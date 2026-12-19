#pragma once

#ifdef __has_feature
#define HARNESS_MEMORY_HAS_FEATURE(feature) __has_feature(feature)
#else
#define HARNESS_MEMORY_HAS_FEATURE(feature) 0
#endif

#if defined(__SANITIZE_ADDRESS__) || HARNESS_MEMORY_HAS_FEATURE(address_sanitizer)
#include <sanitizer/asan_interface.h>
#define HARNESS_MEMORY_ASAN 1
#define HARNESS_ASAN_POISON(addr, size) ASAN_POISON_MEMORY_REGION((addr), (size))
#define HARNESS_ASAN_UNPOISON(addr, size) ASAN_UNPOISON_MEMORY_REGION((addr), (size))
#else
#define HARNESS_MEMORY_ASAN 0
#define HARNESS_ASAN_POISON(addr, size) ((void)0)
#define HARNESS_ASAN_UNPOISON(addr, size) ((void)0)
#endif

#if HARNESS_MEMORY_HAS_FEATURE(memory_sanitizer)
#include <sanitizer/msan_interface.h>
#define HARNESS_MSAN_UNINIT(addr, size) __msan_allocated_memory((addr), (size))
#else
#define HARNESS_MSAN_UNINIT(addr, size) ((void)0)
#endif

#if !defined(NDEBUG) || defined(__SANITIZE_THREAD__) || HARNESS_MEMORY_HAS_FEATURE(thread_sanitizer)
#define HARNESS_MEMORY_CHECK_THREAD 1
#else
#define HARNESS_MEMORY_CHECK_THREAD 0
#endif

#undef HARNESS_MEMORY_HAS_FEATURE
