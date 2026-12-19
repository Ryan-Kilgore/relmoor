cmake_minimum_required(VERSION 3.19)
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
    include(../scripts/application/clang.cmake)
    harness_clang_defaults(C CXX)
    project(harness LANGUAGES C CXX)
    harness_require_clang(C CXX)
endif()

if(NOT CMAKE_BUILD_TYPE AND NOT CMAKE_CONFIGURATION_TYPES)
    set(CMAKE_BUILD_TYPE RelWithDebInfo CACHE STRING "Build configuration" FORCE)
endif()

set(PG_CONFIG "" CACHE FILEPATH "Path to the pinned PostgreSQL 19.0 pg_config")
option(RELMOOR_APPLICATION "Build the QUIC coding application in the PostgreSQL extension" OFF)
option(RELMOOR_PROVIDER_TEST_FIXTURE "Enable the loopback-only provider fixture in an application test build" OFF)
option(RELMOOR_BENCH_STAGE_PROFILE "Enable intrusive fixture-only benchmark stage tracing" OFF)
if(RELMOOR_BENCH_STAGE_PROFILE AND CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
    message(FATAL_ERROR "Configure the repository root for benchmark stage tracing")
endif()
set(RELMOOR_NATIVE_DIR "${CMAKE_CURRENT_SOURCE_DIR}/../.local/application/native/current" CACHE PATH "Pinned application dependencies")
if(NOT PG_CONFIG)
    message(FATAL_ERROR "Set PG_CONFIG to the pinned PostgreSQL 19.0 pg_config")
endif()

function(pg_config output option)
    execute_process(
        COMMAND "${PG_CONFIG}" "${option}"
        OUTPUT_VARIABLE value
        OUTPUT_STRIP_TRAILING_WHITESPACE
        COMMAND_ERROR_IS_FATAL ANY
    )
    set("${output}" "${value}" PARENT_SCOPE)
endfunction()

pg_config(pg_version --version)
if(NOT pg_version STREQUAL "PostgreSQL 19.0")
    message(FATAL_ERROR "Expected PostgreSQL 19.0; ${PG_CONFIG} reports ${pg_version}")
endif()
pg_config(pg_server_include --includedir-server)
pg_config(pg_include --includedir)
pg_config(pg_cppflags --cppflags)
pg_config(pg_pkglibdir --pkglibdir)
pg_config(pg_sharedir --sharedir)
separate_arguments(pg_cppflags UNIX_COMMAND "${pg_cppflags}")

set(HARNESS_PG_SERVER_INCLUDE "${pg_server_include}" CACHE INTERNAL "PostgreSQL server include dir")
set(HARNESS_PG_INCLUDE "${pg_include}" CACHE INTERNAL "PostgreSQL client include dir")
set(HARNESS_PG_CPPFLAGS "${pg_cppflags}" CACHE INTERNAL "PostgreSQL cppflags")

add_library(harness MODULE src/pg/substrate.cpp)
set_target_properties(harness PROPERTIES
    PREFIX ""
    CXX_STANDARD 23
    CXX_STANDARD_REQUIRED YES
    LIBRARY_OUTPUT_DIRECTORY "${CMAKE_BINARY_DIR}")
target_include_directories(harness SYSTEM PRIVATE "${pg_server_include}" "${pg_include}/internal")
target_compile_options(harness PRIVATE ${pg_cppflags})
set_source_files_properties(src/pg/substrate.cpp src/pg/tool_crypto.cpp PROPERTIES COMPILE_OPTIONS -fno-exceptions)

find_package(Python3 REQUIRED COMPONENTS Interpreter)

set(sql_root "${CMAKE_CURRENT_SOURCE_DIR}/sql")
set(sql_assembler "${sql_root}/assemble.py")
set(substrate_sql_files
    "${sql_root}/substrate/00-state.sql"
    "${sql_root}/substrate/10-graph.sql"
    "${sql_root}/substrate/11-step.sql"
    "${sql_root}/substrate/20-work.sql"
    "${sql_root}/substrate/30-mail.sql"
    "${sql_root}/substrate/40-views.sql"
    "${sql_root}/substrate/50-grants.sql")

set(substrate_install_sql "${CMAKE_BINARY_DIR}/harness--1.0.sql")
add_custom_command(
    OUTPUT "${substrate_install_sql}"
    COMMAND "${Python3_EXECUTABLE}" -I -B "${sql_assembler}"
        --root "${sql_root}" --output "${substrate_install_sql}"
        ${substrate_sql_files}
    DEPENDS "${sql_assembler}" ${substrate_sql_files}
    VERBATIM)
add_custom_target(harness_substrate_sql DEPENDS "${substrate_install_sql}")

install(TARGETS harness LIBRARY DESTINATION "${pg_pkglibdir}")
set(control_file "${CMAKE_CURRENT_SOURCE_DIR}/harness.control")
set(install_sql "${substrate_install_sql}")

if(RELMOOR_APPLICATION)
    set(app_version "0.0.1")
    target_compile_definitions(harness PRIVATE "RELMOOR_MODULE_VERSION=\"${app_version}\"")
    find_package(Threads REQUIRED)
    set(OPENSSL_USE_STATIC_LIBS OFF)
    if(NOT TARGET OpenSSL::Crypto)
        find_package(OpenSSL 3...<4 REQUIRED COMPONENTS Crypto)
    endif()
    if(NOT OPENSSL_CRYPTO_LIBRARY MATCHES "\\.so(\\.|$)")
        message(FATAL_ERROR "The application requires host shared OpenSSL 3")
    endif()
    find_library(RELMOOR_CURL NAMES curl libcurl.so.4 REQUIRED)
    if(NOT RELMOOR_CURL MATCHES "\\.so(\\.|$)")
        message(FATAL_ERROR "The application requires the pinned host shared libcurl")
    endif()
    if(NOT TARGET harness_quic)
        add_subdirectory("${CMAKE_CURRENT_SOURCE_DIR}/../transport" "${CMAKE_CURRENT_BINARY_DIR}/relmoor-transport")
    endif()

    target_include_directories(harness PRIVATE "${CMAKE_CURRENT_SOURCE_DIR}/src")

    add_subdirectory(src/util)
    add_library(harness_attachments INTERFACE)
    target_compile_features(harness_attachments INTERFACE cxx_std_23)
    target_include_directories(harness_attachments INTERFACE "${CMAKE_CURRENT_SOURCE_DIR}/src")
    target_link_libraries(harness_attachments INTERFACE harness_wire)

    add_library(harness_http STATIC src/provider/http.cpp)
    target_compile_definitions(harness_http PRIVATE "RELMOOR_MODULE_VERSION=\"${app_version}\"")
    set_target_properties(harness_http PROPERTIES POSITION_INDEPENDENT_CODE ON)
    target_compile_features(harness_http PUBLIC cxx_std_23)
    target_include_directories(harness_http PUBLIC "${CMAKE_CURRENT_SOURCE_DIR}/src")
    target_include_directories(harness_http SYSTEM PUBLIC "${RELMOOR_NATIVE_DIR}/include")
    target_link_libraries(harness_http PUBLIC harness_reactor "${RELMOOR_CURL}" Threads::Threads)

    add_library(harness_provider STATIC
        src/provider/provider.cpp src/provider/transfer.cpp src/provider/oauth.cpp src/provider/responses.cpp
        src/provider/stream.cpp src/provider/identity.cpp src/provider/projection.cpp)
    set_target_properties(harness_provider PROPERTIES POSITION_INDEPENDENT_CODE ON)
    target_link_libraries(harness_provider PUBLIC harness_http harness_json harness_wire OpenSSL::Crypto)
    target_sources(harness PRIVATE
        src/pg/pg.c src/pg/memory/context.c src/pg/memory/arena.cpp src/pg/channel.c src/pg/association.c src/pg/lanes.c
        src/pg/replay.c src/pg/dispatch.c src/pg/credential_channel.c src/pg/credential_store.c
        src/pg/principal.c src/pg/step.c src/pg/identity.c src/pg/session.c src/pg/admission.c src/pg/summaries.c src/pg/history.c
        src/pg/inference_final.c src/pg/inference_begin.c src/pg/inference_failure.c src/pg/lease.c src/pg/storage.c src/pg/tool.c src/pg/tool_settle.c src/pg/tool_render.c src/pg/tool_offer.c src/pg/tool_crypto.cpp
        src/session/authority.cpp
        src/runtime/record.cpp src/runtime/io.cpp src/runtime/db.cpp
        src/runtime/worker.cpp src/runtime/db_actor.cpp src/runtime/db_tools.cpp src/runtime/db_delivery.cpp src/runtime/io_actor.cpp src/runtime/io_actor_routes.cpp src/runtime/io_actor_replay.cpp src/runtime/io_actor_provider.cpp src/runtime/io_replay.cpp)
    target_link_libraries(harness PRIVATE harness_quic harness_provider harness_attachments OpenSSL::Crypto)
    target_link_options(harness PRIVATE LINKER:--exclude-libs,ALL)

    if(RELMOOR_PROVIDER_TEST_FIXTURE)
        target_compile_definitions(harness_provider PRIVATE RELMOOR_PROVIDER_TEST_FIXTURE=1)
        target_compile_definitions(harness PRIVATE RELMOOR_PROVIDER_TEST_FIXTURE=1)
        target_sources(harness PRIVATE ../application/tests/pg_memory.cpp ../application/tests/pg_tool_fixture.c ../application/tests/pg_identity_fixture.c)
    endif()

    set(app_sql_files
        "${sql_root}/app/00-roles.sql"
        "${sql_root}/app/10-catalog.sql"
        "${sql_root}/app/20-identity.sql"
        "${sql_root}/app/30-tables.sql"
        "${sql_root}/app/40-functions-core.sql"
        "${sql_root}/app/50-functions-v2.sql"
        "${sql_root}/app/60-triggers.sql"
        "${sql_root}/app/70-seed.sql")
    set(app_install_sql "${CMAKE_BINARY_DIR}/harness--${app_version}.sql")
    add_custom_command(
        OUTPUT "${app_install_sql}"
        COMMAND "${Python3_EXECUTABLE}" -I -B "${sql_assembler}"
            --root "${sql_root}" --output "${app_install_sql}"
            --check-app --allow-override harness._public
            ${substrate_sql_files} ${app_sql_files}
        DEPENDS "${sql_assembler}" ${substrate_sql_files} ${app_sql_files}
        VERBATIM)
    add_custom_target(harness_app_sql DEPENDS "${app_install_sql}")
    add_dependencies(harness harness_app_sql)

    set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${control_file}")
    set(install_sql "${app_install_sql}")
    file(READ "${control_file}" control_text)
    string(REPLACE "default_version = '1.0'" "default_version = '${app_version}'" control_text "${control_text}")
    set(control_file "${CMAKE_BINARY_DIR}/harness.control")
    file(WRITE "${control_file}" "${control_text}")
elseif(RELMOOR_PROVIDER_TEST_FIXTURE)
    message(FATAL_ERROR "The provider fixture requires RELMOOR_APPLICATION")
else()
    add_dependencies(harness harness_substrate_sql)
endif()

install(FILES "${control_file}" ${install_sql} DESTINATION "${pg_sharedir}/extension")
