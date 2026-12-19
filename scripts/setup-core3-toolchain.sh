#!/usr/bin/env bash
set -euo pipefail

if (( $# )); then
    printf 'usage: %s\n' "$0" >&2
    exit 2
fi
if [[ $(uname -s) != Linux || $(uname -m) != x86_64 ]]; then
    printf 'Core3 toolchain provisioning requires Linux x86_64\n' >&2
    exit 1
fi
for tool in curl tar zstd sha256sum git python3 realpath cmp flock; do
    command -v "$tool" >/dev/null || { printf 'required tool not found: %s\n' "$tool" >&2; exit 1; }
done
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
source "$root/scripts/core3-toolchain.sh"
core3_local_path "$core3_state"
mkdir -p -- "$core3_state"
# Serialize provisioners without storing state outside the checkout.
exec {lock}<"$core3_state"
flock -x "$lock"
trap 'printf "Core3 setup failed; inspect local state under %s before retrying.\n" "$core3_state" >&2' ERR
core3_clean_environment

if [[ ! -e $core3_state/lean && ! -L $core3_state/lean ]]; then
    staging=$(mktemp -d "$core3_state/lean-install.XXXXXXXX")
    trap 'rm -rf -- "$staging"' EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    archive="$staging/lean.tar.zst"
    curl --fail --location --silent --show-error --output "$archive" \
        https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst
    digest=7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d
    (cd -- "$staging" && printf '%s  lean.tar.zst\n' "$digest" | sha256sum --strict --check)
    printf 'Lean 4.35.0 archive SHA-256: %s\n' "$digest"
    mkdir -- "$staging/lean"
    tar --zstd --extract --file "$archive" --directory "$staging/lean" --strip-components=1
    mv -T -- "$staging/lean" "$core3_state/lean"
    rm -rf -- "$staging"
    trap - EXIT INT TERM
fi
core3_check_lean
"$core3_lean" --version

for path in "$core3_project" "$core3_packages" "$core3_state/cache" "$core3_state/tmp"; do
    core3_local_path "$path"
done
mkdir -p -- "$core3_project" "$core3_state/cache" "$core3_state/tmp"
for file in lean-toolchain lakefile.toml lake-manifest.json; do
    target="$core3_project/$file"
    core3_local_path "$target"
    if [[ ! -e $target && ! -L $target ]]; then
        cp -- "$core3_inputs/$file" "$target"
    fi
done
core3_check_inputs
export PATH="$core3_state/lean/bin:$PATH"
export MATHLIB_CACHE_DIR="$core3_state/cache" TMPDIR="$core3_state/tmp"
cd -- "$core3_project"
lake --keep-toolchain env true
core3_check_inputs
core3_check_packages
lake --keep-toolchain exe cache get "${core3_modules[@]}"
core3_check_inputs
core3_check_cache
printf 'PASS: repo-local Lean 4.35.0 and pinned Mathlib cache (%s direct imports)\n' "${#core3_modules[@]}"
