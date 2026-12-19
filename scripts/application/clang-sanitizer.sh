#!/usr/bin/env bash
# Select compiler-rt from the same installation as the compiler drivers.
harness_sanitizer_flags() {
    local mode=$1 name runtime_dir cxx_runtime_dir
    local common='-O1 -g -fno-omit-frame-pointer -fno-optimize-sibling-calls'
    sanitizer_link=
    sanitizer_runtime=
    case "$mode" in
        asan) name=asan; sanitizer_flag=-fsanitize=address,undefined ;;
        ubsan) name=ubsan_standalone; sanitizer_flag=-fsanitize=undefined ;;
        tsan) name=tsan; sanitizer_flag=-fsanitize=thread ;;
        msan) sanitizer_flag=-fsanitize=memory ;;
        *) return 2 ;;
    esac
    sanitizer_compile="$common $sanitizer_flag"
    if [[ $mode == asan || $mode == ubsan ]]; then
        sanitizer_compile+=' -fno-sanitize-recover=all'
    elif [[ $mode == msan ]]; then
        sanitizer_compile+=' -fsanitize-memory-track-origins=2'
        return
    fi
    runtime_dir=$(realpath -e -- "$("$CC" -print-runtime-dir)") &&
        cxx_runtime_dir=$(realpath -e -- "$("$CXX" -print-runtime-dir)") &&
        [[ $runtime_dir == "$cxx_runtime_dir" ]] ||
        { echo 'Clang C and C++ must use the same compiler-rt directory' >&2; return 1; }

    sanitizer_runtime=$runtime_dir/libclang_rt.$name.so
    if [[ ! -r $sanitizer_runtime ]]; then
        sanitizer_runtime=$runtime_dir/libclang_rt.$name-$(uname -m).so
    fi
    [[ -r $sanitizer_runtime ]] ||
        { printf 'Missing shared Clang runtime %s in %s\n' "$name" "$runtime_dir" >&2; return 1; }
    sanitizer_link="-shared-libsan -Wl,-rpath,$runtime_dir"
}

harness_symbolizer() {
    local major
    major=$("$CC" -dumpversion)
    command -v "${LLVM_SYMBOLIZER_PATH:-llvm-symbolizer-${major%%.*}}" ||
        { [[ -z ${LLVM_SYMBOLIZER_PATH:-} ]] && command -v llvm-symbolizer; }
}
