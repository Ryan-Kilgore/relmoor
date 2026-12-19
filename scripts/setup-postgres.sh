#!/usr/bin/env bash
set -euo pipefail

if (( $# )); then
    printf 'usage: %s\n' "$0" >&2
    exit 2
fi
if [[ $(uname -s) != Linux || $(uname -m) != x86_64 ]]; then
    printf 'PostgreSQL provisioning requires Linux x86_64\n' >&2
    exit 1
fi
for tool in curl tar xz gzip bzip2 sha256sum gcc g++ make perl realpath flock m4 bison flex; do
    if ! command -v "$tool" >/dev/null; then
        printf 'required host tool not found: %s\n' "$tool" >&2
        exit 1
    fi
done
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
state="$root/.local/postgres"
if [[ $(realpath -m -- "$state") != "$state" ]]; then
    printf 'refusing redirected PostgreSQL state: %s\n' "$state" >&2
    exit 1
fi
mkdir -p -- "$state"
exec {lock}<"$state"
flock -x "$lock"
work=$(mktemp -d "$state/build.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
export CC=gcc CXX=g++ TMPDIR="$work"
jobs=$(nproc)

build() {
    local name=$1 url=$2 digest=$3
    shift 3
    local prefix="$state/$name" archive="$work/${url##*/}" source="$work/$name"
    if [[ -L $prefix || ( -e $prefix && ! -d $prefix ) ]]; then
        printf 'unexpected installation path: %s\n' "$prefix" >&2
        return 1
    fi
    if [[ -d $prefix ]]; then
        if [[ ! -f $prefix/.source-sha256 || $(<"$prefix/.source-sha256") != "$digest" ]]; then
            printf 'conflicting installation at %s; move it aside before retrying\n' "$prefix" >&2
            return 1
        fi
        return
    fi
    local log="$state/$name.build.log"
    printf 'Building %s (log: %s)\n' "$name" "$log"
    curl -fsSL --output "$archive" "$url"
    printf '%s  %s\n' "$digest" "$archive" | sha256sum --strict --check
    mkdir -- "$source"
    tar -xf "$archive" -C "$source" --strip-components=1
    if ! (
        cd -- "$source"
        ./configure --prefix="$prefix" "$@" &&
            make -j "$jobs" &&
            make install DESTDIR="$work/stage"
    ) >"$log" 2>&1; then
        tail -30 -- "$log" >&2
        return 1
    fi
    printf '%s\n' "$digest" > "$work/stage$prefix/.source-sha256"
    mv -T -- "$work/stage$prefix" "$prefix"
}

build postgresql-19.0 https://ftp.postgresql.org/pub/source/v19.0/postgresql-19.0.tar.bz2 \
    a89fd70efbad6a08c7dbed8d4872e3af30170d9e5ca9dc7906523be95b4e692d \
    --without-icu --without-readline --without-zlib \
    'CFLAGS=-O2 -g -fno-omit-frame-pointer'

bin="$state/postgresql-19.0/bin"
[[ $("$bin/pg_config" --version) == 'PostgreSQL 19.0' ]]
test -r "$("$bin/pg_config" --includedir-server)/postgres.h"
"$bin/postgres" --version
printf 'PASS: PostgreSQL 19.0 server and development headers (%s)\n' "$bin/pg_config"
