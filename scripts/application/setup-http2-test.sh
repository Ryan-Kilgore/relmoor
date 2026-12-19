#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
cache=$root/.local/application/http2-wheels
mkdir -p "$cache"
cd -- "$cache"
exec 9>.lock
flock 9
base=https://files.pythonhosted.org/packages
fetch() {
    local member=$1 wheel=${1##*/} pin
    pin=$(grep -F "  $wheel" "$root/toolchain/application/http2.sha256")
    if [[ ! -f $wheel ]]; then
        curl -fsSL --retry 2 --max-time 30 -o "$wheel.part" "$base/$member"
        printf '%s  %s\n' "${pin%% *}" "$wheel.part" | sha256sum --strict --check --status
        mv -T -- "$wheel.part" "$wheel"
    fi
}
fetch 69/b2/119f6e6dcbd96f9069ce9a2665e0146588dc9f88f29549711853645e736a/h2-4.3.0-py3-none-any.whl
fetch 07/c6/80c95b1b2b94682a72cbdbfb85b81ae2daffa4291fbfa1b1464502ede10d/hpack-4.1.0-py3-none-any.whl
fetch 48/30/47d0bf6072f7252e6521f3447ccfa40b421b6824517f82854703d0f5a98b/hyperframe-6.1.0-py3-none-any.whl
sha256sum --strict --check "$root/toolchain/application/http2.sha256"
