#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
source "$root/scripts/core3-toolchain.sh"
core3_clean_environment
core3_check_lean
src="$root/oracle/lean"
ref="$root/reference/core3-v1/formalization/core3"
objects="$core3_state/oracle-lean"
core3_local_path "$objects"

# Source digests keep the interpreted entry point from loading obsolete objects.
cache_key() {
    sha256sum -- "$src"/*.lean "$root/evidence/manifests/core3-v1.sha256" \
        "$core3_inputs/lake-manifest.json" "$core3_inputs/lean-toolchain" | sha256sum | cut -d ' ' -f 1
}

case ${1:-} in
    build)
        core3_check_inputs
        core3_check_packages
        core3_check_cache
        mkdir -p -- "$objects"
        rm -f -- "$objects/ready"
        key=$(cache_key)
        python3 -I -B - "$core3_lean" "$core3_packages" "$ref" "$src" "$objects" <<'PY'
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys

lean, packages, reference, adapter, objects = map(Path, sys.argv[1:])
sources = {}
for directory in (reference, adapter):
    for path in directory.glob('*.lean'):
        if path.stem in sources:
            sys.exit(f'duplicate Lean module: {path.stem}')
        sources[path.stem] = path

graph = {}
def visit(name):
    if name in graph:
        return
    imports = re.findall(r'^import\s+([^\n]+)', sources[name].read_text(), re.M)
    graph[name] = [mod for line in imports for mod in line.split() if mod in sources]
    for dep in graph[name]:
        visit(dep)

visit('Main')
libraries = sorted(packages.glob('*/.lake/build/lib/lean'))
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [objects, *libraries])))
for name in TopologicalSorter(graph).static_order():
    path = sources[name]
    cmd = [lean, '-R', path.parent, '-o', objects / f'{name}.olean', path]
    if path.parent == adapter:
        cmd[1:1] = ['-E', 'warning']
    print(f'Building {name}', flush=True)
    subprocess.run(cmd, env=env, check=True)
print(f'PASS: {len(graph)} Lean modules built for oracle')
PY
        [[ $key == "$(cache_key)" ]]
        printf '%s\n' "$key" > "$objects/ready"
        ;;
    run)
        if [[ ! -f $objects/ready || $(<"$objects/ready") != "$(cache_key)" ]]; then
            printf 'Oracle not built for current inputs; run bash oracle/lean/oracle.sh build\n' >&2
            exit 1
        fi
        export LEAN_PATH="$objects"
        for lib in "$core3_packages"/*/.lake/build/lib/lean; do
            LEAN_PATH+=":$lib"
        done
        exec "$core3_lean" -R "$src" --run "$src/Main.lean"
        ;;
    *)
        printf 'usage: bash oracle/lean/oracle.sh {build|run}\n' >&2
        exit 2
        ;;
esac
