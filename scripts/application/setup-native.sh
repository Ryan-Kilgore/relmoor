#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd -P)
source "$root/scripts/application/clang.sh"
harness_select_clang
state=$root/.local/application
cache=$state/downloads
installs=$state/native/installs
lock=$root/toolchain/application/native.sha256
if [[ $(uname -s)-$(uname -m) != Linux-x86_64 ]]; then
    echo 'RELMOOR application native provisioning requires Linux x86_64' >&2
    exit 1
fi
mkdir -p "$cache" "$installs"
exec 9>"$state/setup-native.lock"
flock 9
fetch() {
    local file=$1 url=$2
    if [[ ! -f $cache/$file ]]; then
        curl -fLSs --retry 2 "$url" -o "$cache/$file.part"
        mv -- "$cache/$file.part" "$cache/$file"
    fi
}
fetch curl.tar.gz https://codeload.github.com/curl/curl/tar.gz/refs/tags/curl-8_18_0
fetch protobuf.tar.gz https://codeload.github.com/protocolbuffers/protobuf/tar.gz/refs/tags/v3.21.12
fetch ngtcp2.tar.gz https://codeload.github.com/ngtcp2/ngtcp2/tar.gz/9fe7f7b37e7a3d241693beade68be6282ef9975e
fetch picotls.tar.gz https://codeload.github.com/h2o/picotls/tar.gz/b84869f41414b6d0148db7728f1cf12f5b544874
fetch picotest.tar.gz https://codeload.github.com/h2o/picotest/tar.gz/a99858e0c33b97b24cd09ceae729f2be33ec01e1
fetch liburing.tar.gz https://codeload.github.com/axboe/liburing/tar.gz/4566d0b274b268d6caa47ea3a1f66ea25cb16746
fetch yyjson.tar.gz https://codeload.github.com/ibireme/yyjson/tar.gz/refs/tags/0.13.0
(
    cd "$cache"
    sha256sum --strict --check "$lock"
)
jobs=${RELMOOR_BUILD_JOBS:-4}
transport_flags=${RELMOOR_NATIVE_TRANSPORT_CFLAGS:-}
transport_link=${RELMOOR_NATIVE_TRANSPORT_LINK:-}
transport_cmake=()
if [[ -n $transport_flags ]]; then
    transport_cmake=(-DCMAKE_C_FLAGS="$transport_flags"
        -DCMAKE_C_FLAGS_RELEASE=-DNDEBUG -DCMAKE_EXE_LINKER_FLAGS="$transport_link")
fi
key=$({
    sha256sum < "$lock"
    sha256sum < "$0"
    printf '%s\n' "$CC" "$CXX" "${CPPFLAGS:-}" "${CFLAGS:-}" "${CXXFLAGS:-}" "${LDFLAGS:-}"
    printf '%s\n' "$transport_flags" "$transport_link"
    "$CC" --version
    "$CXX" --version
    cmake --version
    pkg-config --modversion openssl
} | sha256sum | cut -d' ' -f1)
prefix=$installs/$key

complete() {
    local install=$1 item
    for item in \
        bin/protoc lib/libprotobuf.a lib/libprotobuf-lite.a lib/libprotoc.a \
        lib/cmake/protobuf/protobuf-config.cmake include/google/protobuf/message_lite.h \
        lib/libngtcp2.a lib/libngtcp2_crypto_picotls.a include/ngtcp2/ngtcp2.h include/ngtcp2/ngtcp2_crypto_picotls.h \
        lib/libpicotls-core.a lib/libpicotls-openssl.a include/picotls.h include/picotls/openssl.h \
        lib/liburing.a include/liburing.h include/liburing/io_uring.h include/liburing/compat.h \
        include/liburing/io_uring_version.h include/liburing/io_uring/query.h include/liburing/barrier.h \
        include/yyjson.h lib/libyyjson.a include/curl/curl.h \
        share/licenses/{liburing,ngtcp2,picotls,picotest,yyjson,protobuf,curl}; do
        [[ -s $install/$item ]] || return 1
    done
    [[ -x $install/bin/protoc ]] && [[ $("$install/bin/protoc" --version) == 'libprotoc 3.21.12' ]]
}

work=$(mktemp -d "$state/native-stage.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
if [[ -e $prefix ]]; then
    if [[ ! -f $prefix/.build-key || $(<"$prefix/.build-key") != "$key" ]] || ! complete "$prefix"; then
        printf 'Incomplete pinned native kit at %s; move it aside before retrying.\n' "$prefix" >&2
        exit 1
    fi
else
    stage=$work/install
    mkdir -p "$stage"/{include,lib,share/licenses}
    tar xzf "$cache/curl.tar.gz" -C "$stage/include" --strip-components=2 curl-curl-8_18_0/include/curl

    unpack() {
        mkdir -p "$work/$1"
        tar xzf "$cache/$1.tar.gz" -C "$work/$1" --strip-components=1
    }
    for dependency in protobuf picotls ngtcp2 liburing yyjson; do unpack "$dependency"; done
    tar xzf "$cache/picotest.tar.gz" --strip-components=1 -C "$work/picotls/deps/picotest"
    common=(-G Ninja -DCMAKE_BUILD_TYPE=Release -DCMAKE_INSTALL_PREFIX="$stage" \
        -DCMAKE_INSTALL_LIBDIR=lib -DCMAKE_POSITION_INDEPENDENT_CODE=ON -DBUILD_SHARED_LIBS=OFF)

    cmake -S "$work/protobuf" -B "$work/protobuf-build" "${common[@]}" \
        -Dprotobuf_BUILD_TESTS=OFF -Dprotobuf_WITH_ZLIB=OFF
    cmake --build "$work/protobuf-build" --parallel "$jobs"
    cmake --install "$work/protobuf-build"

    # Picotls enables Brotli automatically if pkg-config finds it. The QUIC
    # adapter uses neither certificate compression nor the alternate engines.
    PKG_CONFIG_PATH= PKG_CONFIG_LIBDIR="$work" cmake -S "$work/picotls" -B "$work/picotls-build" \
        "${common[@]}" "${transport_cmake[@]}" -DOPENSSL_USE_STATIC_LIBS=OFF \
        -DWITH_DTRACE=OFF -DWITH_FUSION=OFF -DWITH_AEGIS=OFF -DWITH_MBEDTLS=OFF
    cmake --build "$work/picotls-build" --parallel "$jobs" --target picotls-core picotls-openssl
    install -m 644 "$work/picotls-build"/libpicotls-{core,openssl}.a "$stage/lib/"
    cp -a "$work/picotls/include/." "$stage/include/"

    cmake -S "$work/ngtcp2" -B "$work/ngtcp2-build" "${common[@]}" "${transport_cmake[@]}" -DOPENSSL_USE_STATIC_LIBS=OFF \
        -DENABLE_LIB_ONLY=ON -DENABLE_STATIC_LIB=ON -DENABLE_SHARED_LIB=OFF -DBUILD_TESTING=OFF \
        -DENABLE_PICOTLS=ON -DENABLE_OPENSSL=OFF -DPICOTLS_INCLUDE_DIR="$stage/include" \
        -DPICOTLS_LIBRARIES="$stage/lib/libpicotls-openssl.a;$stage/lib/libpicotls-core.a"
    cmake --build "$work/ngtcp2-build" --parallel "$jobs"
    cmake --install "$work/ngtcp2-build"

    (
        cd "$work/liburing"
        ./configure --prefix="$stage"
        make -C src -j "$jobs" CC="$CC" LIBURING_CFLAGS="-fPIC $transport_flags" liburing.a
        install -m 644 src/liburing.a "$stage/lib/"
        install -m 644 src/include/liburing.h "$stage/include/"
        for header in io_uring.h compat.h barrier.h io_uring_version.h io_uring/query.h; do
            install -D -m 644 "src/include/liburing/$header" "$stage/include/liburing/$header"
        done
    )
    # yyjson's compile-time limit rejects depth >= the setting (root container is depth 1).
    cmake -S "$work/yyjson" -B "$work/yyjson-build" "${common[@]}" \
        -DYYJSON_READER_DEPTH_LIMIT=33 -DYYJSON_DISABLE_NON_STANDARD=ON
    cmake --build "$work/yyjson-build" --parallel "$jobs"
    cmake --install "$work/yyjson-build"

    notices=$stage/share/licenses
    install -m 644 "$work/ngtcp2/COPYING" "$notices/ngtcp2"
    install -m 644 "$work/liburing/LICENSE" "$notices/liburing"
    install -m 644 "$work/yyjson/LICENSE" "$notices/yyjson"
    install -m 644 "$work/protobuf/LICENSE" "$notices/protobuf"
    tar -xOzf "$cache/curl.tar.gz" curl-curl-8_18_0/COPYING > "$notices/curl"
    awk '{print} $0 == " */" {exit}' "$work/picotls/include/picotls.h" > "$notices/picotls"
    awk '{print} $0 == " */" {exit}' "$work/picotls/deps/picotest/picotest.c" > "$notices/picotest"

    complete "$stage" || { printf 'Provisioned native kit failed completeness check\n' >&2; exit 1; }
    printf '%s\n' "$key" > "$stage/.build-key"
    mv -T -- "$stage" "$prefix"
fi

if [[ ${RELMOOR_NATIVE_SELECT:-1} == 0 ]]; then
    printf 'RELMOOR_NATIVE_DIR=%s\n' "$prefix"
else
    ln -s "installs/$key" "$work/current"
    mv -Tf -- "$work/current" "$state/native/current"
fi
printf 'Pinned native kit: %s (%s)\n' "$prefix" "$("$prefix/bin/protoc" --version)"
