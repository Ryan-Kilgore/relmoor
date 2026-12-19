cmake_minimum_required(VERSION 3.19)
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
    include(../scripts/application/clang.cmake)
    harness_clang_defaults(CXX)
    project(relmoor_transport LANGUAGES CXX)
    harness_require_clang(CXX)
endif()

set(RELMOOR_NATIVE_DIR "${CMAKE_CURRENT_SOURCE_DIR}/../.local/application/native/current" CACHE PATH
    "Pinned RELMOOR C++ transport dependencies (scripts/application/setup-native.sh)")
set(OPENSSL_USE_STATIC_LIBS OFF)
if(NOT TARGET OpenSSL::Crypto)
    find_package(OpenSSL 3...<4 REQUIRED COMPONENTS Crypto)
endif()
if(NOT TARGET protobuf::libprotobuf-lite)
    set(protobuf_DIR "${RELMOOR_NATIVE_DIR}/lib/cmake/protobuf")
    find_package(Protobuf 3.21.12.0 EXACT CONFIG REQUIRED NO_DEFAULT_PATH PATHS "${protobuf_DIR}")
endif()

set(native "${RELMOOR_NATIVE_DIR}/lib")
function(relmoor_transport_library target)
    add_library(${target} STATIC ${ARGN})
    set_target_properties(${target} PROPERTIES POSITION_INDEPENDENT_CODE ON)
    target_compile_features(${target} PUBLIC cxx_std_23)
    target_include_directories(${target} PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}/src")
endfunction()

relmoor_transport_library(harness_tls src/quic/tls.cpp)
target_include_directories(harness_tls SYSTEM PUBLIC "${RELMOOR_NATIVE_DIR}/include")
target_link_libraries(harness_tls PUBLIC "${native}/libngtcp2_crypto_picotls.a" "${native}/libngtcp2.a"
    "${native}/libpicotls-openssl.a" "${native}/libpicotls-core.a" OpenSSL::Crypto)

relmoor_transport_library(harness_reactor src/reactor.cpp)
target_include_directories(harness_reactor SYSTEM PRIVATE "${RELMOOR_NATIVE_DIR}/include")
target_link_libraries(harness_reactor PUBLIC "${native}/liburing.a")
if(RELMOOR_PROVIDER_TEST_FIXTURE)
    target_compile_definitions(harness_reactor PUBLIC HARNESS_TRANSPORT_METRICS=1)
endif()

set(proto_root "${CMAKE_CURRENT_SOURCE_DIR}/../proto")
set(proto "${proto_root}/harness.proto")
set(generated "${CMAKE_CURRENT_BINARY_DIR}/harness.pb")
add_custom_command(
    OUTPUT "${generated}.cc" "${generated}.h"
    COMMAND protobuf::protoc -I "${proto_root}" "--cpp_out=${CMAKE_CURRENT_BINARY_DIR}" "${proto}"
    DEPENDS "${proto}" protobuf::protoc VERBATIM)
add_library(harness_messages STATIC "${generated}.cc")
set_target_properties(harness_messages PROPERTIES POSITION_INDEPENDENT_CODE ON)
target_include_directories(harness_messages PUBLIC "${CMAKE_CURRENT_BINARY_DIR}" "${CMAKE_CURRENT_SOURCE_DIR}/include")
target_link_libraries(harness_messages PUBLIC protobuf::libprotobuf-lite)
relmoor_transport_library(harness_wire src/wire/preface.cpp src/wire/proof.cpp src/wire/auth.cpp
    src/wire/validation.cpp src/wire/lanes.cpp)
target_include_directories(harness_wire PUBLIC "${CMAKE_CURRENT_BINARY_DIR}")
target_link_libraries(harness_wire PUBLIC OpenSSL::Crypto harness_messages)

relmoor_transport_library(harness_raw_quic src/quic/transport.cpp src/quic/scheduler.cpp)
target_link_libraries(harness_raw_quic PUBLIC harness_tls harness_reactor)

relmoor_transport_library(harness_quic src/quic/session.cpp src/quic/session_ingress.cpp)
target_link_libraries(harness_quic PUBLIC harness_raw_quic harness_wire)
