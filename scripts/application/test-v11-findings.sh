#!/usr/bin/env bash
set -euo pipefail
umask 077
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
case $# in
    0) ;;
    2) [[ $1 == --case && $2 != -* ]] || { echo 'usage: test-v11-findings.sh [--case ID]' >&2; exit 2; } ;;
    *) echo 'usage: test-v11-findings.sh [--case ID]' >&2; exit 2 ;;
esac
runner="$root/application/tests/v11-findings/run.py"
if (( $# )); then python3 -I -B "$runner" --check-id "$2"; fi
"$root/scripts/application/check-verification-pins.sh" >&2
source "$root/scripts/core3-toolchain.sh"
core3_clean_environment

blocked() { printf 'BLOCKED: %s\n' "$1" >&2; exit 78; }
jar="$root/.local/model-tools/tla2tools.jar"
if [[ -L $jar || $(realpath -m -- "$jar") != "$jar" ]]; then
    echo "redirected TLC jar path: $jar" >&2
    exit 1
fi
[[ -e $jar ]] || blocked 'TLC jar missing; run just setup-models.'
[[ -f $jar ]] || { echo "not a regular TLC jar: $jar" >&2; exit 1; }
printf '%s  %s\n' 936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88 "$jar" |
    sha256sum --strict --check >&2
if [[ -x /usr/bin/java ]]; then
    java=/usr/bin/java
else
    java=$(command -v java) || blocked 'Java is not available on PATH.'
fi
[[ -x $java ]] || blocked 'Java executable is not available.'
java=$(realpath -- "$java")

core3_local_path "$core3_lean" && core3_local_path "$core3_state/tmp" &&
    core3_local_path "$core3_packages" || exit 1
[[ -x $core3_lean && -d $core3_packages ]] || blocked 'Core3 toolchain is not ready; run just setup-core3.'
for input in lean-toolchain lakefile.toml lake-manifest.json; do
    core3_local_path "$core3_project/$input" || exit 1
    [[ -f $core3_project/$input ]] || blocked 'Core3 Lake inputs are missing; run just setup-core3.'
done
while IFS= read -r package; do
    core3_local_path "$core3_packages/$package" || exit 1
    [[ -d $core3_packages/$package ]] || blocked "Core3 package $package is missing; run just setup-core3."
done < <(python3 -I -B -c 'import json,sys; print(*(p["name"] for p in json.load(open(sys.argv[1]))["packages"]), sep="\n")' \
    "$core3_inputs/lake-manifest.json")
for module in "${core3_modules[@]}"; do
    file="$core3_packages/mathlib/.lake/build/lib/lean/${module//./\/}.olean"
    core3_local_path "$file" || exit 1
    [[ -f $file ]] || blocked 'Core3 Mathlib objects are missing; run just setup-core3.'
done
{ core3_check_lean && core3_check_inputs && core3_check_packages && core3_check_cache; } >&2 || exit 1
export TMPDIR="$core3_state/tmp"
mkdir -p -- "$TMPDIR"
exec python3 -I -B "$runner" "$core3_lean" "$core3_packages" "$java" "$@"
