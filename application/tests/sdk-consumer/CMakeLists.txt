cmake_minimum_required(VERSION 3.19)
if(CMAKE_SOURCE_DIR STREQUAL CMAKE_CURRENT_SOURCE_DIR)
    project(relmoor_consumer LANGUAGES CXX)
    add_subdirectory(../../../sdk relmoor-sdk)
endif()

add_executable(sdk-consumer main.cpp)
target_link_libraries(sdk-consumer PRIVATE relmoor::sdk)
set_target_properties(sdk-consumer PROPERTIES RUNTIME_OUTPUT_DIRECTORY "${CMAKE_BINARY_DIR}")
