#!/usr/bin/env python3
"""Assemble PostgreSQL extension SQL scripts with static hygiene checks.

Concatenates ordered SQL source files with section markers and rejects:
  - duplicate function definitions within the assembled app layer (outside explicit overrides)
  - historical schema patching (ALTER TABLE ... ADD COLUMN / DROP CONSTRAINT) inside app/
"""
from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path

FUNC_RE = re.compile(
    r"^\s*CREATE\s+(?:OR\s+REPLACE\s+)?FUNCTION\s+([a-zA-Z0-9_.\"]+)\s*\(",
    re.MULTILINE | re.IGNORECASE,
)
PATCH_RE = re.compile(
    r"^\s*ALTER\s+TABLE\b[^\n;]*\b(?:ADD\s+COLUMN|DROP\s+CONSTRAINT)\b",
    re.MULTILINE | re.IGNORECASE,
)


# The install DDL uses unquoted identifiers. Preserve an entire multiword
# type before deciding whether its leading word names a parameter.
TYPE_ALIASES = {
    "double precision": "float8", "character varying": "varchar", "boolean": "bool",
    "decimal": "numeric", "integer": "int4", "int": "int4", "bigint": "int8", "smallint": "int2",
    "timestamp with time zone": "timestamptz", "timestamp without time zone": "timestamp",
    "time with time zone": "timetz", "time without time zone": "time", "real": "float4",
}


def normalize_sig(raw: str) -> str:
    name, rest = raw.split("(", 1)
    _, args = arguments(rest, 0)
    return signature(name, args)


def signature(name, args):
    types = []
    for arg in args:
        if arg and arg[0] == "out":
            continue
        if arg and arg[0] in ("in", "inout", "variadic"):
            arg = arg[1:]
        if not arg:
            raise ValueError(f"missing SQL argument type in {name}")
        def type_name(words):
            return " ".join(words).replace(" . ", ".").replace(" []", "[]")
        whole = type_name(arg)
        if len(arg) > 1 and whole.removesuffix("[]") not in TYPE_ALIASES and arg[1] not in (".", "[]"):
            whole = type_name(arg[1:])
        base = whole.removesuffix("[]").removeprefix("pg_catalog.")
        types.append(TYPE_ALIASES.get(base, base) + ("[]" if whole.endswith("[]") else ""))
    return f"{name.strip().lower()}({','.join(types)})"


# Only scan a declaration's argument list. Quoted strings and identifiers
# consume their own delimiters, including doubled quotes. Discard defaults
# and type modifiers while tracking nested expressions and array literals.
TOKEN = re.compile(r"""\s+|--[^\n]*|/\*.*?\*/|'(?:''|[^'])*'|"(?:""|[^"])*"|(?P<tag>\$(?:[A-Za-z_]\w*)?\$).*?(?P=tag)|[\w$]+|.""", re.S)


def arguments(text, start):
    args, words, stack = [], [], []
    default = False
    for token in TOKEN.finditer(text, start):
        word = token[0]
        if word.isspace() or word.startswith(("--", "/*")):
            continue
        if word in ("(", "["):
            if word == "[" and not stack and not default and (not words or words[-1] != "[]"):
                words.append("[]")
            stack.append(")" if word == "(" else "]")
        elif stack:
            if word == stack[-1]:
                stack.pop()
        elif word in (",", ")"):
            if words:
                args.append(words)
            if word == ")":
                return token.end(), args
            words, default = [], False
        elif word.lower() in ("default", "="):
            default = True
        elif not default:
            words.append(word if word.startswith('"') else word.lower())
    raise ValueError("unterminated SQL function signature")


def declarations(text):
    for match in FUNC_RE.finditer(text):
        _, args = arguments(text, match.end())
        name = match.group(1).lower()
        yield match.start(), name, signature(name, args)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--output", required=True, type=Path)
    ap.add_argument("--root", required=True, type=Path)
    ap.add_argument("--check-app", action="store_true")
    ap.add_argument("--allow-override", action="append", default=[])
    ap.add_argument("files", nargs="+", type=Path)
    args = ap.parse_args()

    allowed = {name.lower() for name in args.allow_override}
    seen_funcs: dict[str, Path] = {}
    chunks: list[str] = []
    errors: list[str] = []

    for path in args.files:
        rel = path.relative_to(args.root).as_posix()
        text = path.read_text(encoding="utf-8")
        is_app = rel.startswith("app/")

        if args.check_app and is_app:
            for m in PATCH_RE.finditer(text):
                line = text.count("\n", 0, m.start()) + 1
                errors.append(
                    f"{rel}:{line}: historical ALTER TABLE patch in declarative app SQL: {m.group(0).strip()}"
                )

        for offset, func_name, sig in declarations(text):
            if is_app and sig in seen_funcs:
                prev_rel = seen_funcs[sig].relative_to(args.root).as_posix()
                if func_name not in allowed:
                    line = text.count("\n", 0, offset) + 1
                    errors.append(
                        f"{rel}:{line}: duplicate function definition {func_name} (already defined in {prev_rel})"
                    )
            seen_funcs[sig] = path

        chunks.append(f"-- === {rel} ===\n{text.rstrip()}\n")

    if errors:
        for err in errors:
            print(f"sql-assemble error: {err}", file=sys.stderr)
        return 1

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text("\n".join(chunks), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
