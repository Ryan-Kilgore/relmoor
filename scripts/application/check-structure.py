#!/usr/bin/env python3
"""Structural and type-discipline checks for RELMOOR C/C++ sources.

Enforces:
  1. Production C/C++ file size ceiling (1000 lines).
  2. Struct/class boolean-flag ceiling (8 bool members).
  3. No raw wire opcode literals in transport/src/quic/ (use transport/src/wire/lanes.hpp).
  4. No raw ExecutionStatus::Phase integers in extension/src/pg/ (use HARNESS_PHASE_*).
  5. No new SQL fixture entry points in hot PG C modules.
"""

from __future__ import annotations

import argparse
import pathlib
import re
import sys

SOURCE_DIRS = (
    "transport/src",
    "transport/include",
    "extension/src",
    "sdk/src",
    "sdk/include",
)
SOURCE_SUFFIXES = {".c", ".cc", ".cpp", ".h", ".hpp"}

MAX_FILE_LINES = 1000
MAX_STRUCT_BOOLS = 8

COMMENT_RE = re.compile(r"//[^\n]*|/\*.*?\*/", re.DOTALL)
STRING_RE = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'')
STRUCT_HEAD_RE = re.compile(r"\b(?:struct|class)\s+([A-Za-z_][A-Za-z0-9_:]*)\s*(?:final\s*)?(?::[^{;]+)?\{")
BOOL_DECL_RE = re.compile(r"(?:(?<=^)|(?<=[;{}]))\s*bool\s+([^;{}()]+);")

RAW_WIRE_OPCODE_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    (
        re.compile(r"\bopcode\s*==\s*(?:\(\s*[^)]*\?\s*\d+\s*:\s*\d+\s*\)|\d+)"),
        "raw wire opcode comparison; use wire::RunnerToolOpcode, wire::ServerToolOpcode, "
        "wire::reliable_ping_opcode, wire::reliable_pong_opcode, or wire::stream_update_opcode "
        "from transport/src/wire/lanes.hpp",
    ),
    (
        re.compile(r"\bsend_child\s*\([^,]+,\s*\d+\s*,"),
        "raw numeric opcode passed to send_child(); use wire::RunnerToolOpcode or "
        "wire::ServerToolOpcode from transport/src/wire/lanes.hpp",
    ),
    (
        re.compile(r"\bout\[0\]\s*=\s*(?:\d+|[^;]*\?\s*\d+\s*:\s*\d+)\s*;"),
        "raw numeric opcode written to out[0]; use wire::RunnerToolOpcode or "
        "wire::ServerToolOpcode from transport/src/wire/lanes.hpp",
    ),
]

RAW_PG_PHASE_PATTERNS: list[tuple[re.Pattern[str], str]] = [
    (
        re.compile(r"\bphase\s*=\s*[1-9]\d*\s*;"),
        "raw ExecutionStatus::Phase integer; use HARNESS_PHASE_* from extension/src/pg/session.h",
    ),
    (
        re.compile(r"\bappend_tool_status\s*\([^,]+,[^,]+,\s*\d+\s*,"),
        "raw ExecutionStatus::Phase integer in append_tool_status(); use HARNESS_PHASE_* "
        "from extension/src/pg/session.h",
    ),
]

PG_FIXTURE_FUNC_RE = re.compile(r"\bPG_FUNCTION_INFO_V1\s*\(\s*[A-Za-z0-9_]*fixture[A-Za-z0-9_]*\s*\)")


def strip_comments_and_strings(text: str) -> str:
    def blank(match: re.Match[str]) -> str:
        return "\n" * match.group(0).count("\n")

    no_comments = COMMENT_RE.sub(blank, text)
    return STRING_RE.sub(lambda m: '""' + "\n" * m.group(0).count("\n"), no_comments)


def iter_sources(root: pathlib.Path) -> list[pathlib.Path]:
    files: list[pathlib.Path] = []
    for rel in SOURCE_DIRS:
        base = root / rel
        if not base.exists():
            continue
        for path in sorted(base.rglob("*")):
            if path.is_file() and path.suffix in SOURCE_SUFFIXES:
                files.append(path)
    return files


def count_struct_bools(cleaned: str) -> list[tuple[str, int, int]]:
    """Return (type_name, line_number, bool_field_count) for each struct/class body."""
    results: list[tuple[str, int, int]] = []
    for match in STRUCT_HEAD_RE.finditer(cleaned):
        name = match.group(1)
        open_brace = match.end() - 1
        depth = 0
        pos = open_brace
        body_chars: list[str] = []
        while pos < len(cleaned):
            ch = cleaned[pos]
            if ch == "{":
                depth += 1
                if depth > 1:
                    body_chars.append("{")
            elif ch == "}":
                depth -= 1
                if depth == 0:
                    break
                body_chars.append("}")
            elif depth == 1:
                body_chars.append(ch)
            pos += 1
        if depth != 0:
            continue
        # Only inspect depth-1 declarations (ignore nested structs and method bodies).
        top_level = "".join(body_chars)
        # Strip any empty brace blocks left by nested structs/methods so declarations stay clean.
        top_level = re.sub(r"\{[^{}]*\}", ";", top_level)
        bool_count = 0
        for decl in BOOL_DECL_RE.finditer(top_level):
            names = decl.group(1)
            # Count declarators separated by commas outside angle/bracket/brace initializers.
            in_nested = 0
            commas = 0
            for c in names:
                if c in "<([{":
                    in_nested += 1
                elif c in ">)]}":
                    in_nested = max(0, in_nested - 1)
                elif c == "," and in_nested == 0:
                    commas += 1
            bool_count += commas + 1
        line_no = cleaned.count("\n", 0, match.start()) + 1
        results.append((name, line_no, bool_count))
    return results


def check_repo(root: pathlib.Path) -> list[str]:
    errors: list[str] = []
    for path in iter_sources(root):
        rel = path.relative_to(root).as_posix()
        raw = path.read_text(encoding="utf-8", errors="replace")
        lines = raw.splitlines()
        line_count = len(lines)

        if line_count > MAX_FILE_LINES:
            errors.append(
                f"{rel}: {line_count} lines exceeds ceiling {MAX_FILE_LINES}. "
                "Split along a lane or feature seam instead of growing this file."
            )

        cleaned = strip_comments_and_strings(raw)

        for name, line_no, bool_count in count_struct_bools(cleaned):
            if bool_count > MAX_STRUCT_BOOLS:
                errors.append(
                    f"{rel}:{line_no}: {name} has {bool_count} bool fields (ceiling {MAX_STRUCT_BOOLS}). "
                    "Replace boolean state flags with a std::variant phase state machine "
                    "(see docs/cpp23-standard.md §4)."
                )

        if rel.startswith("transport/src/quic/"):
            for pattern, guidance in RAW_WIRE_OPCODE_PATTERNS:
                for m in pattern.finditer(cleaned):
                    line_no = cleaned.count("\n", 0, m.start()) + 1
                    errors.append(f"{rel}:{line_no}: {guidance}")

        if rel.startswith("extension/src/pg/") and path.suffix == ".c":
            for pattern, guidance in RAW_PG_PHASE_PATTERNS:
                for m in pattern.finditer(cleaned):
                    line_no = cleaned.count("\n", 0, m.start()) + 1
                    errors.append(f"{rel}:{line_no}: {guidance}")

            fixture_count = len(PG_FIXTURE_FUNC_RE.findall(cleaned))
            if fixture_count:
                errors.append(
                    f"{rel}: {fixture_count} PG_FUNCTION_INFO_V1(*fixture*) entry points "
                    "(ceiling 0). Keep test fixtures out of hot PG modules."
                )

    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path(__file__).resolve().parents[2])
    args = parser.parse_args()
    errors = check_repo(args.root.resolve())
    if errors:
        for err in errors:
            print(f"FAIL: {err}", file=sys.stderr)
        return 1
    print("PASS: structural and type-discipline checks")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
