#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
"$root/scripts/gates/check-freeze.sh"
source "$root/scripts/core3-toolchain.sh"
core3_clean_environment
if ! { core3_check_lean && core3_check_inputs && core3_check_packages && core3_check_cache &&
       core3_local_path "$core3_state/tmp"; }; then
    printf 'Core3 toolchain is not ready; run scripts/setup-core3-toolchain.sh from the repository root.\n' >&2
    exit 1
fi
export TMPDIR="$core3_state/tmp"
mkdir -p -- "$TMPDIR"
checker="$root/reference/core3-v1/formalization/core3/check.py"
exec python3 -I -B - "$checker" "$core3_lean" "$core3_packages" "$@" <<'PY'
import importlib.util
from pathlib import Path
import subprocess
import sys

_, checker, lean, packages, *modules = sys.argv
spec = importlib.util.spec_from_file_location("frozen_core3_check", checker)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module.LEAN = Path(lean)
module.PACKAGES = Path(packages)
sys.argv = [checker, *modules]
try:
    module.main()
except subprocess.CalledProcessError as err:
    print(err, file=sys.stderr)
    sys.exit(err.returncode if err.returncode >= 0 else 128 - err.returncode)
PY
