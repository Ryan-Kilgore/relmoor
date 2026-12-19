#!/usr/bin/env bash
set -euo pipefail

# Build only; keep the fixture and sanitizer diagnostics in the caller's run logs.
if [[ $# != 1 || ! $1 =~ ^(asan|ubsan|tsan|msan)$ ]]; then
    printf 'usage: %s {asan|ubsan|tsan|msan}\n' "$0" >&2
    exit 2
fi
mode=$1

fail() {
    printf '%s\n' "$*" >&2
    exit 1
}

[[ $(uname -s) == Linux && $(uname -m) == x86_64 ]] || fail 'Sanitizer kits require Linux x86_64'
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)

source "$root/scripts/application/clang.sh"
source "$root/scripts/application/clang-sanitizer.sh"
harness_select_clang
harness_sanitizer_flags "$mode"
symbolizer=$(harness_symbolizer) || fail 'llvm-symbolizer not found (set LLVM_SYMBOLIZER_PATH)'

if [[ $mode == asan ]]; then
    # pg_config and other upstream short-lived CLI utilities keep allocations
    # until process exit. ASan memory-access and UBSan checks remain enabled.
    export ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0:halt_on_error=1}
fi

jobs=${JOBS:-$(nproc)}
[[ $jobs =~ ^[1-9][0-9]*$ ]] || fail 'JOBS must be a positive integer'

cd -- "$root"
RELMOOR_BUILD_JOBS="$jobs" scripts/application/setup-postgres-networking.sh --stock
stock="$root/.local/postgres"
package=postgresql-19.0
digest=a89fd70efbad6a08c7dbed8d4872e3af30170d9e5ca9dc7906523be95b4e692d
url="https://ftp.postgresql.org/pub/source/v19.0/$package.tar.bz2"
for tool in m4 bison flex; do
    command -v "$tool" >/dev/null || fail "Required host tool not found: $tool"
done

state="$root/.local/sanitize/$mode-system-tools"
prefix="$state/$package"
build="$state/build"
[[ $(realpath -m -- "$state") == "$state" ]] || fail "Refusing redirected sanitizer state: $state"
mkdir -p -- "$state"
exec {lock}<"$state"
flock -x "$lock"
for path in "$prefix" "$build" "$state/pg_config" "$state/postgres.build.log"; do
    [[ ! -L $path ]] || fail "Refusing redirected sanitizer path: $path"
done
work=$(mktemp -d "$state/work.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
export TMPDIR="$work"

# PostgreSQL's Makefiles compile and link in separate invocations. Pass the
# sanitizer selection at link time as well so its tools get the same runtime.
pg_cflags=$sanitizer_compile
pg_ldflags=$sanitizer_flag
if [[ $mode == asan || $mode == ubsan ]]; then
    # The pinned PostgreSQL backend uses cast function pointers in dynahash.
    # Match the previous GCC UBSan coverage for upstream PostgreSQL. Keep
    # Clang's indirect-call check enabled in RELMOOR and the private transport.
    pg_cflags+=' -fno-sanitize=function'
    pg_ldflags+=' -fno-sanitize-recover=all'
fi
pg_ldflags+=" $sanitizer_link"
if [[ $mode == tsan || $mode == msan ]]; then
    pg_cflags+=' -fPIE'
    pg_ldflags+=' -pie'
fi
configure_flags=(--without-icu --without-readline --without-zlib)
if [[ $mode == msan ]]; then
    # Use the installed zoneinfo database so make install does not run zic
    # through uninstrumented libc's timezone file handling.
    [[ -r /usr/share/zoneinfo/UTC ]] || fail 'MSan PostgreSQL requires the system tzdata package'
    # Clang's MSan does not intercept glibc's strlcpy/strlcat. Build
    # PostgreSQL's fallback implementations so their output is visible to it.
    configure_flags+=(--with-system-tzdata=/usr/share/zoneinfo
        ac_cv_func_strlcpy=no ac_cv_func_strlcat=no)
fi

{
    printf 'source=%s\nsource_sha256=%s\n' "$url" "$digest"
    printf 'CC=%s\n' "$CC"
    "$CC" --version
    printf 'CXX=%s\n' "$CXX"
    "$CXX" --version
    printf 'CFLAGS=%s\nCXXFLAGS=%s\nLDFLAGS=%s\n' "$pg_cflags" "$pg_cflags" "$pg_ldflags"
    printf 'module_cxxflags=%s\nmodule_ldflags=%s\nconfigure=%s\n' \
        "$sanitizer_compile" "$sanitizer_link" "${configure_flags[*]}"
    if [[ -n $sanitizer_runtime ]]; then sha256sum -- "$sanitizer_runtime"; fi
    sha256sum -- "$stock/$package/lib/libpq.so"
    for parser in m4 bison flex; do
        printf '%s=%s\n' "$parser" "$(command -v "$parser")"
        "$parser" --version
    done
} > "$work/build-settings"

if ! cmp -s -- "$work/build-settings" "$prefix/.build-settings" ||
   [[ ! -x $prefix/bin/postgres || ! -x $prefix/bin/pg_config || ! -r $prefix/client-lib/libpq.so ]]; then
    if [[ -e $prefix && ( ! -d $prefix || ! -f $prefix/.build-settings ) ]]; then
        fail "Unrecognized sanitizer kit at $prefix"
    fi
    archive="$root/.local/application/downloads/$package.tar.bz2"
    if [[ ! -f $archive ]]; then
        archive="$work/$package.tar.bz2"
        curl -fsSL --output "$archive" "$url"
    fi
    printf '%s  %s\n' "$digest" "$archive" | sha256sum --strict --check
    mkdir -- "$work/source"
    tar -xf "$archive" -C "$work/source" --strip-components=1
    log="$state/postgres.build.log"
    printf 'Building %s PostgreSQL (log: %s)\n' "$mode" "$log"
    if ! (
        cd -- "$work/source"
        CFLAGS="$pg_cflags" CXXFLAGS="$pg_cflags" \
            LDFLAGS="$pg_ldflags" ./configure --prefix="$prefix" "${configure_flags[@]}" &&
            make -j "$jobs" &&
            make install DESTDIR="$work/stage"
    ) >"$log" 2>&1; then
        tail -40 -- "$log" >&2
        fail "PostgreSQL build failed: $log"
    fi
    install_prefix="$work/stage$prefix"
    cp -- "$work/build-settings" "$install_prefix/.build-settings"
    printf '%s\n' "$digest" > "$install_prefix/.source-sha256"

    # Only the frozen Python driver's ctypes client uses this stock libpq. All
    # server binaries, tools, and DSOs in the normal PostgreSQL tree stay instrumented.
    mkdir -- "$install_prefix/client-lib"
    cp -L -- "$stock/$package/lib/libpq.so" "$install_prefix/client-lib/libpq.so"
    if [[ -d $prefix ]]; then mv -T -- "$prefix" "$work/previous"; fi
    if ! mv -T -- "$install_prefix" "$prefix"; then
        if [[ -d $work/previous ]]; then mv -T -- "$work/previous" "$prefix"; fi
        fail "Could not install sanitizer kit at $prefix"
    fi
fi

# CMake gets the actual instrumented kit's pg_config. The fixture also gets
# its bindir/headers/install paths, but loads the separate client through --libdir.
cat > "$work/pg_config" <<'PG_CONFIG'
#!/usr/bin/env bash
set -euo pipefail
state=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
kit="$state/postgresql-19.0"
if [[ $# == 1 && $1 == --libdir ]]; then
    printf '%s\n' "$kit/client-lib"
else
    exec "$kit/bin/pg_config" "$@"
fi
PG_CONFIG
install -m 0755 -- "$work/pg_config" "$state/pg_config"

harness_cmake "$root/extension" "$build" \
    -DPG_CONFIG:FILEPATH="$prefix/bin/pg_config" -DCMAKE_BUILD_TYPE:STRING=Debug \
    -DCMAKE_CXX_FLAGS:STRING="$sanitizer_compile" -DCMAKE_CXX_FLAGS_DEBUG:STRING= \
    -DCMAKE_MODULE_LINKER_FLAGS:STRING="$sanitizer_link"
cmake --build "$build" --parallel "$jobs"

printf 'PG_CONFIG=%q\nSERVER_PG_CONFIG=%q\nBUILD_DIR=%q\nBUILD_SETTINGS=%q\n' \
    "$state/pg_config" "$prefix/bin/pg_config" "$build" "$prefix/.build-settings"
printf 'LLVM_SYMBOLIZER_PATH=%q\n' "$symbolizer"
