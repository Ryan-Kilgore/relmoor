#!/usr/bin/env bash
set -euo pipefail

if (( $# )); then
    printf 'usage: %s\n' "$0" >&2
    exit 2
fi
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
exec python3 -I -B - "$root" <<'PY'
import hashlib
from pathlib import Path
import re
import stat
import sys

REGISTRY = (
    ("evidence/manifests/core3-v1.sha256", "reference/core3-v1", 102),
    ("evidence/manifests/oracle-lean.sha256", "oracle/lean", 8),
    ("evidence/manifests/acceptance-tests.sha256", "tests", 22),
)
LINE = re.compile(rb"([a-f0-9]{64})  ([a-zA-Z0-9._/-]+)")
ROOT = Path(sys.argv[1])


def fail(path, reason):
    raise ValueError(f"{path}: {reason}")


def locate(relative, expected_type):
    path = ROOT
    parts = relative.split("/")
    for i, part in enumerate(parts):
        path /= part
        mode = path.lstat().st_mode
        if stat.S_ISLNK(mode):
            fail(path.relative_to(ROOT), "symlink")
        wanted = expected_type if i == len(parts) - 1 else stat.S_ISDIR
        if not wanted(mode):
            fail(path.relative_to(ROOT), "unexpected file type")
    return path


def inventory(directory):
    for path in sorted(directory.iterdir()):
        mode = path.lstat().st_mode
        name = path.relative_to(ROOT).as_posix()
        if stat.S_ISDIR(mode):
            yield from inventory(path)
        elif stat.S_ISREG(mode):
            yield name
        else:
            fail(name, "symlink" if stat.S_ISLNK(mode) else "unexpected file type")


def verify(manifest, frozen, count):
    raw = locate(manifest, stat.S_ISREG).read_bytes()
    if not raw.endswith(b"\n"):
        fail(manifest, "missing final LF")
    entries = {}
    previous = ""
    for number, line in enumerate(raw[:-1].split(b"\n"), 1):
        match = LINE.fullmatch(line)
        if match is None:
            fail(f"{manifest}:{number}", "malformed entry")
        digest, path = (part.decode("ascii") for part in match.groups())
        if not path.startswith(frozen + "/") or any(part in {"", ".", ".."} for part in path.split("/")):
            fail(f"{manifest}:{number}", f"noncanonical or out-of-root path: {path}")
        if path in entries:
            fail(f"{manifest}:{number}", f"duplicate path: {path}")
        if path < previous:
            fail(f"{manifest}:{number}", f"out-of-order path: {path}")
        entries[path] = digest
        previous = path
    if len(entries) != count:
        fail(manifest, f"expected {count} entries, found {len(entries)}")
    actual = set(inventory(locate(frozen, stat.S_ISDIR)))
    if missing := sorted(entries.keys() - actual):
        fail(missing[0], "missing frozen file")
    if extra := sorted(actual - entries.keys()):
        fail(extra[0], "unexpected file in frozen tree")
    for name, expected in entries.items():
        with locate(name, stat.S_ISREG).open("rb") as frozen_file:
            if hashlib.file_digest(frozen_file, "sha256").hexdigest() != expected:
                fail(name, "SHA-256 digest mismatch")
    print(f"PASS: {Path(frozen).name} ({count} files)")


try:
    for entry in REGISTRY:
        verify(*entry)
except (OSError, ValueError) as err:
    sys.exit(f"check-freeze: {err}")
PY
