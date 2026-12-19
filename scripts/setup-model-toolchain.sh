#!/usr/bin/env bash
set -euo pipefail

if (( $# )); then
    printf 'usage: %s\n' "$0" >&2
    exit 2
fi
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
state="$root/.local/model-tools"
if [[ $(realpath -m -- "$state") != "$state" ]]; then
    printf 'refusing redirected model tool state: %s\n' "$state" >&2
    exit 1
fi
mkdir -p -- "$state"
work=$(mktemp -d "$state/download.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

install_jar() {
    local name=$1 url=$2 digest=$3
    local target="$state/$name" jar="$state/$name"
    if [[ -L $target || ( -e $target && ! -f $target ) ]]; then
        printf 'unexpected model artifact path: %s\n' "$target" >&2
        return 1
    fi
    if [[ ! -e $target ]]; then
        jar="$work/$name"
        curl -fsSL --output "$jar" "$url"
    fi
    printf '%s  %s\n' "$digest" "$jar" | sha256sum --strict --check
    if [[ $jar != "$target" ]]; then
        mv -T -- "$jar" "$target"
    fi
}

install_jar tla2tools.jar https://github.com/tlaplus/tlaplus/releases/download/v1.7.4/tla2tools.jar \
    936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88
install_jar alloy.jar https://github.com/AlloyTools/org.alloytools.alloy/releases/download/v6.2.0/org.alloytools.alloy.dist.jar \
    6b8c1cb5bc93bedfc7c61435c4e1ab6e688a242dc702a394628d9a9801edb78d
printf 'PASS: pinned TLC and Alloy JARs in %s\n' "$state"
