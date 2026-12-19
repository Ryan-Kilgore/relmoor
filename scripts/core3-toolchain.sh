# Shared by provisioning and the offline audit. Callers set root (physical path).
core3_state="$root/.local/core3"
core3_lean="$core3_state/lean/bin/lean"
core3_project="$core3_state/mathlib-project"
core3_packages="$core3_project/.lake/packages"
core3_inputs="$root/toolchain/core3"
core3_lean_build=eb6cafb7290e8bd5f2937522d8d804f58f02bafc
core3_modules=(
    Mathlib.Basic.Rel Mathlib.CategoryTheory.Category.Basic Mathlib.Data.List.Dedup
    Mathlib.Data.List.Induction Mathlib.Data.List.Nodup Mathlib.Data.List.Sublists
    Mathlib.Data.Multiset.Basic
)

core3_local_path() {
    local physical
    physical=$(realpath -m -- "$1") || return
    if [[ $physical != "$root/"* ]]; then
        printf 'out-of-checkout toolchain path: %s -> %s\n' "$1" "$physical" >&2
        return 1
    fi
}

core3_clean_environment() {
    local var
    for var in $(git rev-parse --local-env-vars); do unset "$var"; done
    unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LEAN_CC LEAN_AR LAKE LAKE_HOME ELAN_HOME ELAN_TOOLCHAIN
    for var in "${!MATHLIB_CACHE_@}"; do unset "$var"; done
    unset GIT_CONFIG_SYSTEM GIT_TEMPLATE_DIR
    export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
}

core3_check_lean() {
    local version
    core3_local_path "$core3_lean" || return
    if [[ ! -x $core3_lean ]] || ! version=$("$core3_lean" --version); then
        printf 'missing or unusable Lean: %s\n' "$core3_lean" >&2
        return 1
    fi
    if [[ $version != "Lean (version 4.35.0, "*"commit $core3_lean_build, "* ]]; then
        printf 'unexpected Lean version: %s\n' "$version" >&2
        return 1
    fi
}

core3_check_inputs() {
    local file
    for file in lean-toolchain lakefile.toml lake-manifest.json; do
        core3_local_path "$core3_project/$file" || return
        if ! cmp -s -- "$core3_inputs/$file" "$core3_project/$file"; then
            printf 'missing or mismatched Lake input: %s\n' "$core3_project/$file" >&2
            return 1
        fi
    done
}

core3_check_packages() {
    python3 -I -B - "$core3_inputs/lake-manifest.json" "$core3_packages" "$root" <<'PY'
import json
from pathlib import Path
import subprocess
import sys

lock, packages, root = map(Path, sys.argv[1:])
try:
    for package in json.loads(lock.read_text())["packages"]:
        path = packages / package["name"]
        resolved = path.resolve(strict=True)
        metadata = resolved / ".git"
        if (not resolved.is_relative_to(root) or not metadata.is_dir()
                or metadata.is_symlink() or (metadata / "objects/info/alternates").exists()):
            sys.exit(f"not a self-contained Lake package checkout: {path}")
        git = ["git", "-C", str(path), "rev-parse"]
        top = Path(subprocess.check_output([*git, "--show-toplevel"], text=True).strip())
        head = subprocess.check_output([*git, "HEAD"], text=True).strip()
        if top.resolve() != resolved or head != package["rev"]:
            sys.exit(f"{path}: expected checkout at {package['rev']}, found {head} at {top}")
        print(f"{package['name']}: {head}")
except (OSError, subprocess.CalledProcessError, ValueError, KeyError) as err:
    sys.exit(f"checking Lake packages: {err}")
PY
}

core3_check_cache() {
    local module file
    for module in "${core3_modules[@]}"; do
        file="$core3_packages/mathlib/.lake/build/lib/lean/${module//./\/}.olean"
        core3_local_path "$file" || return
        if [[ ! -f $file ]]; then
            printf 'missing Mathlib object: %s\n' "$file" >&2
            return 1
        fi
    done
}
