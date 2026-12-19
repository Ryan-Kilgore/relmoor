cmake_minimum_required(VERSION 3.19)
project(core3_native_probe LANGUAGES C CXX)

if(NOT RELMOOR_NATIVE_DIR)
    message(FATAL_ERROR "Set RELMOOR_NATIVE_DIR to the pinned native kit")
endif()
set(OPENSSL_USE_STATIC_LIBS OFF)
find_package(OpenSSL 3...<4 REQUIRED COMPONENTS Crypto)
if(NOT OPENSSL_CRYPTO_LIBRARY MATCHES "\\.so(\\.|$)")
    message(FATAL_ERROR "Use the host shared OpenSSL 3")
endif()
set(protobuf_DIR "${RELMOOR_NATIVE_DIR}/lib/cmake/protobuf")
find_package(Protobuf 3.21.12.0 EXACT CONFIG REQUIRED NO_DEFAULT_PATH PATHS "${protobuf_DIR}")
find_library(curl NAMES curl libcurl.so.4 REQUIRED)
if(NOT curl MATCHES "\\.so(\\.|$)")
    message(FATAL_ERROR "Use the host shared libcurl")
endif()
set(lib "${RELMOOR_NATIVE_DIR}/lib")
include_directories(SYSTEM "${RELMOOR_NATIVE_DIR}/include")

add_library(core3-network-link SHARED network.c)
target_link_libraries(core3-network-link PRIVATE
    "${lib}/libngtcp2_crypto_picotls.a" "${lib}/libngtcp2.a"
    "${lib}/libpicotls-openssl.a" "${lib}/libpicotls-core.a"
    "${lib}/liburing.a" OpenSSL::Crypto "${curl}")
target_link_options(core3-network-link PRIVATE LINKER:--exclude-libs,ALL LINKER:-z,defs)

add_subdirectory(../../../extension/src/util harness-json)

set(schema "${CMAKE_CURRENT_SOURCE_DIR}/value.proto")
add_custom_command(OUTPUT value.pb.cc value.pb.h
    COMMAND protobuf::protoc "-I${CMAKE_CURRENT_SOURCE_DIR}" "--cpp_out=${CMAKE_CURRENT_BINARY_DIR}" "${schema}"
    DEPENDS "${schema}" protobuf::protoc VERBATIM)
add_executable(core3-native-probe probe.cpp value.pb.cc)
target_compile_features(core3-native-probe PRIVATE cxx_std_23)
target_include_directories(core3-native-probe PRIVATE "${CMAKE_CURRENT_BINARY_DIR}")
target_link_libraries(core3-native-probe PRIVATE core3-network-link protobuf::libprotobuf-lite harness_json)

add_executable(core3-json-probe json.cpp)
target_link_libraries(core3-json-probe PRIVATE harness_json)
