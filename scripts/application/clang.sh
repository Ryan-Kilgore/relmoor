#!/usr/bin/env bash
# Shared by CMake's initial compiler selection and shell provisioning.
harness_find_clang() {
    local driver=$1 override=$2 path
    if [[ -n $override ]]; then
        path=$(command -v -- "$override") || return
    else
        path=$(command -v "${driver}-22" || command -v "$driver") || return
    fi
    # Preserve the driver basename so clang++ keeps its C++ link defaults.
    realpath -s -- "$path"
}

harness_select_clang() {
    CC=$(harness_find_clang clang "${HARNESS_CC:-${CC:-}}") &&
        CXX=$(harness_find_clang clang++ "${HARNESS_CXX:-${CXX:-}}") ||
        { echo 'Clang C and C++ drivers are required (set HARNESS_CC and HARNESS_CXX)' >&2; return 1; }
    if [[ $("$CC" --version) != *'clang version '* || $("$CXX" --version) != *'clang version '* ]]; then
        printf 'Expected Clang drivers, got %s and %s\n' "$CC" "$CXX" >&2
        return 1
    fi
    export CC CXX
}

harness_cmake() {
    local source=$1 build=$2 compiler cached
    shift 2
    local fresh=()
    if [[ -r $build/CMakeCache.txt ]]; then
        for compiler in C CXX; do
            cached=$(sed -n "s/^CMAKE_${compiler}_COMPILER:[^=]*=//p" "$build/CMakeCache.txt")
            if [[ ( $compiler == C && -n $cached && $cached != "$CC" ) ||
                  ( $compiler == CXX && -n $cached && $cached != "$CXX" ) ]]; then
                fresh=(--fresh)
                break
            fi
        done
    fi
    cmake "${fresh[@]}" -S "$source" -B "$build" -G Ninja \
        -DCMAKE_C_COMPILER:FILEPATH="$CC" -DCMAKE_CXX_COMPILER:FILEPATH="$CXX" "$@"
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
    set -euo pipefail
    case $1 in
        C) harness_find_clang clang "${HARNESS_CC:-${CC:-}}" ;;
        CXX) harness_find_clang clang++ "${HARNESS_CXX:-${CXX:-}}" ;;
        cmake) shift; harness_select_clang; harness_cmake "$@" ;;
    esac
fi
