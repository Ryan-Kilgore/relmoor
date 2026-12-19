#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.."
sha256sum --strict --check <<'EOF'
7456d4cc7b8118c941fa7c14d8aca6d1df714936182e00c69796d02c2ea94f42  evidence/application-v1/publication-baseline.tsv
5d2068ced3d6b48fb3da485c36fe5febcea068afc7a71a46c0714e256bbbe1d0  evidence/manifests/core3-v1.sha256
a0f617a3eac6f6e82bb1f22196206fc5f5c29c9bd86f2bd5030f5a51c9a51ea0  evidence/manifests/oracle-lean.sha256
2366965885c5c47fa5eaed8997622887c4907501cd8f26cc83e02c7469d52561  evidence/manifests/acceptance-tests.sha256
60ff196f2efd4e1fc980f94d06f68d30f92775d9d26c334df21573e34602b46d  toolchain/application/core3-oracle-v1.1.sha256
EOF

python3 -I -B - evidence/application-v1/publication-baseline.tsv <<'PYTHON'
import hashlib
from pathlib import Path
import stat
import sys

root = Path.cwd()
toolchain = root / "toolchain/core3"
toolchain_files = set()
for entry in Path(sys.argv[1]).read_text(encoding="ascii").splitlines():
    expected_mode, expected_digest, name = entry.split("\t")
    path = root / name
    try:
        mode = path.lstat().st_mode
    except FileNotFoundError:
        sys.exit(f"{name}: missing publication baseline input")
    if path.resolve() != path or not stat.S_ISREG(mode):
        sys.exit(f"{name}: expected a regular file without symlinks")
    actual_mode = "100755" if mode & stat.S_IXUSR else "100644"
    if actual_mode != expected_mode:
        sys.exit(f"{name}: expected mode {expected_mode}, got {actual_mode}")
    with path.open("rb") as source:
        if hashlib.file_digest(source, "sha256").hexdigest() != expected_digest:
            sys.exit(f"{name}: publication baseline digest mismatch")
    if path.is_relative_to(toolchain):
        toolchain_files.add(path)
if set(toolchain.iterdir()) != toolchain_files:
    sys.exit("toolchain/core3: unexpected publication baseline inventory")
print("PASS: publication baseline bytes and file modes")
PYTHON
scripts/gates/check-freeze.sh

scope=application/tests/oracle-v11
manifest=toolchain/application/core3-oracle-v1.1.sha256
[[ -d $scope && ! -L $scope && ! -L $manifest ]]
while read -r _ path; do
    [[ -f $path && ! -L $path ]] || { printf 'Not a regular frozen input: %s\n' "$path" >&2; exit 1; }
done < "$manifest"
diff -u <(awk -v scope="$scope/" 'index($2, scope) == 1 { print $2 }' "$manifest") \
    <(find "$scope" -mindepth 1 -print | LC_ALL=C sort)
sha256sum --strict --check "$manifest"
printf 'PASS: core3-oracle/v1.1 freeze\n'
