#!/usr/bin/env bash
set -euo pipefail
if (( $# > 1 )) || [[ ${1:-} != '' && ${1:-} != --stock ]]; then
    printf 'usage: %s [--stock]\n' "$0" >&2
    exit 2
fi
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
source "$root/scripts/application/clang.sh"
harness_select_clang
cache=$root/.local/application/downloads
package=postgresql-19.0
digest=a89fd70efbad6a08c7dbed8d4872e3af30170d9e5ca9dc7906523be95b4e692d
archive=$cache/$package.tar.bz2
flags=(--without-icu --without-readline --without-zlib)
if [[ ${1:-} == --stock ]]; then
    state=$root/.local/postgres
    kit=$package
    export CFLAGS='-O2 -g -fno-omit-frame-pointer'
else
    state=$root/.local/application
    kit=$package-ssl-uring
    flags+=(--with-ssl=openssl --with-liburing)
    "$root/scripts/application/setup-native.sh"
    native=$(realpath -e -- "$state/native/current")
    export CPPFLAGS="-I$native/include" LDFLAGS="-L$native/lib"
    export LIBURING_CFLAGS="-I$native/include" LIBURING_LIBS="$native/lib/liburing.a"
fi

prefix=$state/$kit
[[ $(realpath -m -- "$state") == "$state" &&
   $(realpath -m -- "$cache") == "$cache" && ! -L $prefix ]] ||
    { echo 'Refusing redirected PostgreSQL kit or cache'; exit 1; }
mkdir -p "$state" "$cache"
if [[ $kit == "$package" ]]; then
    # Share the stock kit lock with the historical provisioner.
    exec 9<"$state"
else
    exec 9>"$state/setup-postgres-networking.lock"
fi
flock 9

key=$({
    printf '%s\n' pg-clang-key-v1 "$digest" "${flags[@]}" "$CC" "$CXX" \
        "${CFLAGS:-}" "${CXXFLAGS:-}" "${CPPFLAGS:-}" "${LDFLAGS:-}"
    "$CC" --version
    "$CXX" --version
    if [[ $kit != "$package" ]]; then
        cat "$native/.build-key"
        pkg-config --modversion openssl
    fi
} | sha256sum | cut -d' ' -f1)

check() {
    local target=$1 conf=$1/include/server/pg_config.h
    [[ -x $target/bin/pg_ctl && -x $target/bin/psql && -x $target/bin/initdb && -x $target/bin/postgres &&
       -x $target/bin/pg_config && -r $target/include/server/postgres.h && -r $conf ]] &&
    [[ $("$target/bin/pg_config" --version) == 'PostgreSQL 19.0' ]] &&
    if [[ $kit != "$package" ]]; then
        grep -qx '#define USE_OPENSSL 1' "$conf" && grep -qx '#define USE_LIBURING 1' "$conf"
    fi
}
if [[ ! -r $prefix/.build-key || $(<"$prefix/.build-key") != "$key" ]] || ! check "$prefix"; then
    if [[ -e $prefix ]] &&
        { [[ ! -d $prefix ]] ||
          [[ ! -r $prefix/.build-key && ! -r $prefix/.source-sha256 ]]; }; then
        printf 'Unrecognized PostgreSQL kit at %s\n' "$prefix" >&2
        exit 1
    fi
    for tool in m4 bison flex; do
        command -v "$tool" >/dev/null || { printf 'Required host tool not found: %s\n' "$tool" >&2; exit 1; }
    done
    work=$(mktemp -d "$state/pg-build.XXXXXXXX")
    trap 'rm -rf -- "$work"' EXIT
    if [[ ! -f $archive ]]; then
        download=$(mktemp "$cache/$package.XXXXXXXX")
        trap 'rm -rf -- "$work"; rm -f -- "$download"' EXIT
        curl -fsSL --retry 2 -o "$download" "https://ftp.postgresql.org/pub/source/v19.0/$package.tar.bz2"
        printf '%s  %s\n' "$digest" "$download" | sha256sum --strict --check
        mv -T -- "$download" "$archive"
    fi
    printf '%s  %s\n' "$digest" "$archive" | sha256sum --strict --check
    mkdir -- "$work/src"
    tar -xf "$archive" -C "$work/src" --strip-components=1
    log=$state/$kit.build.log
    printf 'Building %s (log: %s)\n' "$kit" "$log"
    if ! (
        cd -- "$work/src"
        ./configure --prefix="$prefix" "${flags[@]}" &&
            make -j "${RELMOOR_BUILD_JOBS:-4}" && make install DESTDIR="$work/stage"
    ) > "$log" 2>&1; then
        tail -50 -- "$log" >&2
        exit 1
    fi
    stage=$work/stage$prefix
    check "$stage" || { echo 'Incomplete staged PostgreSQL kit' >&2; exit 1; }
    printf '%s\n' "$key" > "$stage/.build-key"
    printf '%s\n' "$digest" > "$stage/.source-sha256"
    # Keep a rollback copy until installation of the fresh kit succeeds.
    if [[ -d $prefix ]]; then mv -T -- "$prefix" "$work/previous"; fi
    if ! mv -T -- "$stage" "$prefix"; then
        if [[ -d $work/previous ]]; then mv -T -- "$work/previous" "$prefix"; fi
        exit 1
    fi
fi
"$prefix/bin/pg_config" --version --configure --includedir-server
printf 'PASS: PostgreSQL 19 kit (%s/bin)\n' "$prefix"
