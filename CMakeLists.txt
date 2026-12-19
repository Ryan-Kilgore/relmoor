cmake_minimum_required(VERSION 3.19)
include(scripts/application/clang.cmake)
harness_clang_defaults(C CXX)
project(relmoor LANGUAGES C CXX)
harness_require_clang(C CXX)

if(NOT CMAKE_BUILD_TYPE AND NOT CMAKE_CONFIGURATION_TYPES)
    set(CMAKE_BUILD_TYPE RelWithDebInfo CACHE STRING "Build configuration" FORCE)
endif()

option(RELMOOR_APPLICATION "Build the QUIC coding application in the PostgreSQL extension" ON)
option(RELMOOR_PROVIDER_TEST_FIXTURE "Enable the loopback-only provider fixture in an application test build" OFF)
option(RELMOOR_BENCH_STAGE_PROFILE "Enable intrusive fixture-only benchmark stage tracing" OFF)
option(RELMOOR_BUILD_EXTENSION "Build the PostgreSQL harness extension" ON)
option(RELMOOR_BUILD_SDK "Build the standalone C++ Backend SDK" ON)

if(RELMOOR_BENCH_STAGE_PROFILE AND NOT RELMOOR_PROVIDER_TEST_FIXTURE)
    message(FATAL_ERROR "Benchmark stage tracing requires RELMOOR_PROVIDER_TEST_FIXTURE")
endif()

if(RELMOOR_BENCH_STAGE_PROFILE AND NOT (RELMOOR_APPLICATION AND RELMOOR_BUILD_EXTENSION AND RELMOOR_BUILD_SDK))
    message(FATAL_ERROR "Benchmark stage tracing requires the application extension and SDK")
endif()

if(RELMOOR_APPLICATION OR RELMOOR_BUILD_SDK)
    add_subdirectory(transport)
endif()

if(RELMOOR_BUILD_SDK)
    add_subdirectory(sdk)
endif()

if(RELMOOR_BUILD_EXTENSION)
    add_subdirectory(extension)
endif()

add_custom_target(product)
foreach(component IN ITEMS harness relmoor_sdk)
    if(TARGET ${component})
        add_dependencies(product ${component})
    endif()
endforeach()

if(RELMOOR_APPLICATION)
    add_subdirectory(application EXCLUDE_FROM_ALL)
endif()
