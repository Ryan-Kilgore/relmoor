#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
mode=audit
if [[ ${1:-} == --oracle-v11 ]]; then mode=oracle; shift; exec 4>&1 1>&2; fi
"$root/scripts/application/check-verification-pins.sh"
archive="$root/toolchain/application/core3-v1.1.tar.gz"
printf '%s  %s\n' 09cde6fb071899bcdbc5b46b1decdef1b65391bd8822ba146ce86cc6d636288b "$archive" | sha256sum --strict --check
source "$root/scripts/core3-toolchain.sh"
core3_clean_environment
if ! { core3_check_lean && core3_check_inputs && core3_check_packages && core3_check_cache &&
       core3_local_path "$core3_state/tmp"; }; then
    echo 'BLOCKED: Core3 toolchain is not ready; run scripts/setup-core3-toolchain.sh.' >&2
    exit 1
fi
export TMPDIR="$core3_state/tmp"
mkdir -p -- "$TMPDIR"
import_dir=$(mktemp -d "$TMPDIR/corpus-v1.1.XXXXXX")
trap 'rm -rf -- "$import_dir"' EXIT
if [[ $mode == oracle ]]; then exec 1>&4 4>&-; fi
full=0
if (( $# == 0 )); then full=1; fi
summarize() {
    awk -v full="$full" '
    { print; fflush() }
    /^kernel audit: [0-9]+ declarations$/ { declarations += $3 }
    /warning:/ { warnings++ }
    /^PASS: [0-9]+ fresh modules; transitive axiom audit$/ { modules = $2 }
    END {
        if (!modules) exit 1
        printf "Audit summary: %d modules; %d declarations; %d warnings\n", modules, declarations, warnings
        if (warnings || (full && (modules != 93 || declarations != 8669))) exit 1
    }'
}
consumer=cat
if [[ $mode == audit ]]; then consumer=summarize; fi
python3 -I -B - "$archive" "$import_dir" "$core3_lean" "$core3_packages" "$root" "$mode" "$@" 3<&0 <<'PY' | "$consumer"
import importlib.util
from pathlib import Path
import subprocess
import sys
import tarfile

_, archive, directory, lean, packages, root, mode, *modules = sys.argv
with tarfile.open(archive, "r:gz") as tar:
    members = tar.getmembers()
    seen = set()
    for member in members:
        parts = member.name.split("/")
        ancestor = parts == ["formalization"] and member.isdir()
        subtree = parts[:2] == ["formalization", "core3"] and (
            member.isdir() or (len(parts) > 2 and member.isfile())
        )
        if (not (ancestor or subtree) or any(part in ("", ".", "..") for part in parts)
                or member.name in seen):
            raise SystemExit(f"Rejected corpus archive member: {member.name!r}")
        seen.add(member.name)
    tar.extractall(directory, members=members, filter="data")
if mode == "oracle":
    import os
    os.dup2(3, 0)
    driver = Path(root) / "application/tests/oracle-v11/verify.py"
    os.execv(sys.executable, [sys.executable, "-I", "-B", str(driver), directory, lean, packages, *modules])
checker = Path(directory) / "formalization/core3/check.py"
spec = importlib.util.spec_from_file_location("release_core3_check", checker)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module.LEAN = Path(lean)
module.PACKAGES = Path(packages)
sys.argv = [str(checker), *modules]
try:
    module.main()
except subprocess.CalledProcessError as err:
    print(err, file=sys.stderr)
    sys.exit(err.returncode if err.returncode >= 0 else 128 - err.returncode)
PY
