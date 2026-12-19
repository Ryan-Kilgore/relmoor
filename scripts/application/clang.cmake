function(harness_clang_defaults)
    foreach(lang IN LISTS ARGN)
        if(NOT DEFINED CMAKE_${lang}_COMPILER)
            execute_process(
                COMMAND bash "${CMAKE_CURRENT_FUNCTION_LIST_DIR}/clang.sh" "${lang}"
                OUTPUT_VARIABLE compiler
                OUTPUT_STRIP_TRAILING_WHITESPACE
                COMMAND_ERROR_IS_FATAL ANY)
            set(CMAKE_${lang}_COMPILER "${compiler}" CACHE FILEPATH "Clang ${lang} compiler")
        endif()
    endforeach()
endfunction()

function(harness_require_clang)
    foreach(lang IN LISTS ARGN)
        if(NOT CMAKE_${lang}_COMPILER_ID STREQUAL "Clang")
            message(FATAL_ERROR "RELMOOR requires Clang for ${lang}. Configure a fresh build directory with Clang.")
        endif()
    endforeach()
endfunction()
