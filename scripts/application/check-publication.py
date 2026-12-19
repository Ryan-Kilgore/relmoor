#!/usr/bin/env python3
"""Audit the tracked working bytes, or a standalone source archive, offline."""

import gzip
import hashlib
import html
import io
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tarfile
import unicodedata
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[2]
ORACLE = 'toolchain/application/core3-v1.1.tar.gz'
ORACLE_SHA = '09cde6fb071899bcdbc5b46b1decdef1b65391bd8822ba146ce86cc6d636288b'
ORACLE_INVENTORY = '0eeaf228b0feaad9f1354ee91c06874e1af25eb3459faa1be7fccba3247d997b'
UPSTREAM_CHECK = '0a4386439c7124f7a7fd53a937c880ef77ec35d6f139bd5f5f70364bdec76929'
UPSTREAM_PATHS = {f'{p}formalization/core3/check.py' for p in ('reference/core3-v1/', ORACLE + '!')}
HISTORICAL = ('reference/core3-v1/', 'evidence/reports/', 'extension/review/', 'tests/protocol/fixture.md')
# Original substrate receipts; the exception is to the .log suffix only.
RECEIPTS = {
    'evidence/reports/phase-0-audit.log': '57142bb451340ca9beaf41e8cdab1d5310b3af0f62200a0bf7bc088619144cf4',
    'evidence/reports/phase-6-asan.log': '37221b0dce55831ce0c3417807dcd1ac0f3ab5ee7bb360b99312d1af92c6f1ee',
    'evidence/reports/phase-6-lean-audit.log': 'eab4b02c3b68aa7fc89d32792511d980aef53cd9eadb440edd9587b420a8701a',
    'evidence/reports/phase-6-mailbox-audit.log': '3921b4c4172550afd93c9414c5c02321987dac00bc29c1314f6f9cc9c88f531a',
    'evidence/reports/phase-6-release.log': '76b253c7b1e5983b697d299504c5d767ee1b8d570dc0c5ba4dd37aba1024b69a',
    'evidence/reports/phase-6-tsan.log': '967d1efde46660ffe98d7a86d607d1f85258e859cfffd27c0f7942cf3d6fac2d',
}
MAX_BYTES = 16 * 1024 * 1024
LOCAL_PATH = re.compile(rb'(?:/(?:home|Users)/[^/\s]+/|/(?:tmp|var/tmp)/[^/\s]*/\.local/|[A-Z]:\\Users\\)')
CREDENTIAL = re.compile(
    rb'-----BEGIN (?:[A-Z0-9]+ )*PRIVATE KEY(?: BLOCK)?-----'
    rb'|\b(?:https?|postgres(?:ql)?|ssh)://[^@/:\s<>]+:[^@/\s<>]+@'
    rb'|\b(?:sk-(?:proj-|svcacct-)?[A-Za-z0-9_-]{20,}|gh[pousr]_[A-Za-z0-9]{30,}'
    rb'|github_pat_[A-Za-z0-9_]{30,}|(?:AKIA|ASIA)[A-Z0-9]{16})\b'
    rb'|\bBearer[ \t]+[A-Za-z0-9_./+=-]{24,}'
    rb'|\beyJ[A-Za-z0-9_-]{8,}\.eyJ[A-Za-z0-9_-]{8,}\.[A-Za-z0-9_-]{8,}'
    rb'|\b(?:access[_-]?token|refresh[_-]?token|api[_-]?key|client[_-]?secret|password)'
    rb'["\']?\s*[:=]\s*["\']?[A-Za-z0-9_./+=-]{24,}', re.IGNORECASE)
MERGE = re.compile(rb'^(?:<{7}(?: |$)|\|{7}(?: |$)|>{7}(?: |$))', re.MULTILINE)
STATE_DIRS = {'.git', '.local', '.omp', '.claude', '.cursor', '.codex', '.idea', '.vscode',
              '.ssh', '.aws', '.config', '.pytest_cache', 'node_modules', '__pycache__', 'pgdata', 'build',
              'profiles'}
ARTIFACT = re.compile(r'\.(?:7z|a|bak|bin|bundle|class|db|dll|dump|dylib|exe|key|ko|log|o|obj|orig|'
                      r'p12|patch|pem|pfx|pyc|rej|s[ow]p|so(?:\.\d+)*|sqlite3?|xz|zip|zst|bz2)$', re.I)
MARKDOWN_TITLE = re.compile(r'^ {0,3}#{1,6}\s+(.+?)\s*$', re.M)
MD_DEST = r'<([^>\n]+)>|((?:[^()\s]|\([^()\s]*\))+)'  # one nested pair, common in file names
INLINE_LINK = re.compile(r'!?\[[^\]\n]*\]\(\s*(?:' + MD_DEST + r')(?=\s|\))')
DEFINITION = re.compile(r'^ {0,3}\[([^\]\n]+)\]:\s*(?:' + MD_DEST + r')', re.M)
REFERENCE_LINK = re.compile(r'!?\[([^\]\n]+)\](?:\[([^\]\n]*)\])?')
HTML_LINK = re.compile(r'<(?:a|img)\s+[^>]*?\b(?:href|src)=["\']([^"\']+)["\']', re.I)
HTML_ANCHOR = re.compile(r'<\w+\s+[^>]*?\b(?:id|name)=["\']([^"\']+)["\']', re.I)


def report(rule, name):
    global errors
    errors += 1
    print(f'{rule}: {ascii(name)}', file=sys.stderr)


def safe_relative(name):
    p = PurePosixPath(name)
    return bool(p.parts) and p.as_posix() == name and not p.is_absolute() and '..' not in p.parts and not any(
        c in name for c in ('\\', '\r', '\n', '\t', '\x00'))


def path_rules(name):
    if not safe_relative(name):
        report('unsafe-path', name)
        return False
    p = PurePosixPath(name)
    lower = p.name.lower()
    if (any(part.lower() in STATE_DIRS or part.startswith('cmake-build-') for part in p.parts)
            or lower.startswith(('.env', '.auth', 'id_ed25519', 'id_rsa'))
            or lower in {'pgpass', '.pgpass', '.pg_service.conf', '.netrc', 'auth.json', 'credentials.json',
                         'postgresql.conf', 'postgresql.auto.conf', 'pg_hba.conf', 'pg_version',
                         'postmaster.pid', 'runner.db', '.ds_store'}):
        report('local-state', name)
    if name not in RECEIPTS and (ARTIFACT.search(p.name) or lower.endswith('~') or lower == 'cmakecache.txt'):
        report('build-or-backup-artifact', name)
    return True


def read_limit(stream):
    data = stream.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise ValueError('oversize input')
    return data


def inventory():
    git = subprocess.run(['git', '-C', ROOT, 'rev-parse', '--show-toplevel'], capture_output=True, check=False)
    if git.returncode == 0 and Path(os.fsdecode(git.stdout.rstrip(b'\n'))).resolve() == ROOT:
        tracked = subprocess.check_output(['git', '-C', ROOT, 'ls-files', '--stage', '-z'])
        for row in tracked.split(b'\x00')[:-1]:
            fields, raw = row.split(b'\t', 1)
            mode, _, stage = fields.split()
            name = os.fsdecode(raw)
            if stage != b'0':
                report('unresolved-index', name)
            elif mode == b'160000':
                report('submodule', name)
            else:
                yield name, {b'100644': 'file', b'100755': 'executable', b'120000': 'symlink'}[mode]
        return

    def onerror(error):
        report('unreadable-directory', os.path.relpath(error.filename, ROOT))

    for folder, dirs, files in os.walk(ROOT, topdown=True, onerror=onerror):
        dirs[:] = [d for d in dirs if d != '__pycache__' and not (
            Path(folder) == ROOT and (d in {'.git', '.local', 'build'} or d.startswith('cmake-build-')))]
        for leaf in list(dirs) + files:
            p = Path(folder, leaf)
            if p.is_symlink() and leaf in dirs:
                dirs.remove(leaf)
            elif leaf in dirs:
                # Empty local profile directories must not escape archive auditing.
                path_rules(p.relative_to(ROOT).as_posix())
                continue
            if p.parent == ROOT and p.name == '.git' and not p.is_symlink():
                continue
            mode = p.lstat().st_mode
            kind = ('symlink' if stat.S_ISLNK(mode) else 'executable' if stat.S_ISREG(mode) and mode & 0o111
                    else 'file' if stat.S_ISREG(mode) else 'special')
            yield p.relative_to(ROOT).as_posix(), kind


def markdown_body(text):
    fence = None
    lines = []
    for line in re.sub(r'<!--.*?-->', '', text, flags=re.S).splitlines():
        match = re.match(r'^ {0,3}(`{3,}|~{3,})(.*)$', line)
        if match and not fence:
            fence = match[1]
        elif match and match[1].startswith(fence) and not match[2].strip():
            fence = None
        elif not fence:
            lines.append(line)
    return '\n'.join(lines)


def headings(text):
    used = set(HTML_ANCHOR.findall(text))
    titles = [(m.start(), m[1]) for m in MARKDOWN_TITLE.finditer(text)]
    titles.extend((m.start(), m[1]) for m in re.finditer(r'^([^\n]+)\n {0,3}(?:=+|-+) *$', text, re.M)
                  if not m[1].startswith((' ', '#', '|', '>')) and m[1].strip())
    for _, title in sorted(titles):
        title = html.unescape(re.sub(r'</?\w+[^>]*>', '', title.rstrip(' #'))).lower()
        title = re.sub(r'!?\[([^]]+)\]\([^)]*\)', r'\1', title)
        slug = ''.join('-' if c == ' ' else c for c in title
                       if c in ' -_' or unicodedata.category(c)[0] in 'LMN')
        anchor = slug
        n = 1
        while anchor in used:
            anchor = f'{slug}-{n}'
            n += 1
        used.add(anchor)
    return used


def destinations(text):
    definitions = {' '.join(m[1].lower().split()): m[2] or m[3] for m in DEFINITION.finditer(text)}
    yield from definitions.values()
    text = DEFINITION.sub('', text)
    # Inspect destinations before suppressing inline code: a link label may contain it.
    for match in INLINE_LINK.finditer(text):
        yield match[1] or match[2]
    text = INLINE_LINK.sub('', text)
    text = re.sub(r'(`+).*?\1', '', text)
    yield from HTML_LINK.findall(text)
    for match in REFERENCE_LINK.finditer(text):
        label = ' '.join((match[2] or match[1]).lower().split())
        if match[2] is not None and label not in definitions:
            # Two adjacent bracketed literals can also be prose; only collapsed
            # references unambiguously request lookup without a definition.
            if match[2] == '':
                yield None


def check_links(docs, names, directories):
    anchors = {name: headings(text) for name, text in docs.items()}
    for name, text in docs.items():
        if name.startswith(HISTORICAL) or name in {'CONTRACT.md', 'PHASES.md', 'docs/verification-matrix.md'}:
            continue
        for target in destinations(text):
            if target is None:
                report('missing-reference-definition', name)
                continue
            try:
                link = urlsplit(html.unescape(target))
                if link.scheme or link.netloc:
                    if link.scheme == 'file':
                        report('local-file-url', name)
                    continue
                path = unquote(link.path, errors='strict')
                fragment = unquote(link.fragment, errors='strict')
                target = name if not path else os.path.normpath(os.path.join(os.path.dirname(name), path))
            except ValueError:
                report('malformed-markdown-link', name)
                continue
            if target not in names and target not in directories:
                report('broken-markdown-path', name)
            elif fragment and target in anchors and fragment not in anchors[target]:
                report('broken-markdown-anchor', name)


def check_text(name, data, executable=False):
    if name in RECEIPTS and hashlib.sha256(data).hexdigest() != RECEIPTS[name]:
        report('historical-receipt-digest', name)
    if not data:
        report('empty-file', name)
    if CREDENTIAL.search(data):
        report('credential-material', name)
    if MERGE.search(data):
        report('merge-marker', name)
    if LOCAL_PATH.search(data) and not (name in UPSTREAM_PATHS and hashlib.sha256(data).hexdigest() == UPSTREAM_CHECK):
        report('host-local-path', name)
    if executable and not re.match(rb'\A#!/usr/bin/env (?:bash|python3)\r?\n', data):
        report('invalid-executable', name)
    if b'\x00' in data or data.startswith((b'\x7fELF', b'!<arch>\n')):
        report('unexpected-binary', name)
        return None
    try:
        return data.decode('utf-8')
    except UnicodeError:
        report('unexpected-binary', name)
        return None


def check_content(name, data, executable=False):
    if data.startswith(b'\x1f\x8b') or name.endswith(('.gz', '.tar')):
        check_archive(name, data)
        if executable:
            report('invalid-executable', name)
        return None
    return check_text(name, data, executable)


def check_archive(name, data):
    expected = name == ORACLE
    if not expected:
        report('unexpected-archive', name)
    elif hashlib.sha256(data).hexdigest() != ORACLE_SHA:
        report('archive-digest', name)
    try:
        if data.startswith(b'\x1f\x8b') or name.endswith('.gz'):
            with gzip.GzipFile(fileobj=io.BytesIO(data)) as stream:
                data = read_limit(stream)
        if not name.endswith(('.tar', '.tar.gz')) and data[257:262] != b'ustar':
            check_text(name + '!payload', data)
            return
        members = set()
        inventory_names = []
        with tarfile.open(fileobj=io.BytesIO(data), mode='r:') as archive:
            for member in archive:
                label = f'{name}!{member.name}'
                inventory_names.append(member.name + ('/' if member.isdir() else ''))
                if not path_rules(member.name) or member.name in members or not (member.isdir() or member.isfile()):
                    report('unsafe-archive-member', label)
                elif member.isfile():
                    # Nested archives are not expected in the research snapshot.
                    with archive.extractfile(member) as stream:
                        check_text(label, read_limit(stream), bool(member.mode & 0o111))
                members.add(member.name)
        if expected:
            listing = ''.join(p + '\n' for p in sorted(inventory_names)).encode('utf-8')
            if len(members) != 98 or hashlib.sha256(listing).hexdigest() != ORACLE_INVENTORY:
                report('archive-inventory', name)
    except (EOFError, OSError, ValueError, tarfile.TarError):
        report('corrupt-or-unreadable-archive', name)


def main():
    global errors
    errors = 0
    names = dict(inventory())
    directories = {p.as_posix() for n in names for p in PurePosixPath(n).parents}
    docs = {}
    for name, kind in names.items():
        if not path_rules(name):
            continue
        path = ROOT / name
        try:
            mode = path.lstat().st_mode
            if path.parent.resolve(strict=True) != path.parent:
                report('symlink-parent', name)
                continue
            if stat.S_ISLNK(mode) and kind == 'symlink':
                target = path.resolve(strict=True).relative_to(ROOT).as_posix()
                if os.path.isabs(os.readlink(path)) or (target not in names and target not in directories):
                    report('untracked-symlink-target', name)
                check_text(name, os.fsencode(os.readlink(path)))
                continue
            if not stat.S_ISREG(mode) or kind not in {'file', 'executable'}:
                report('file-type-mismatch', name)
                continue
            if bool(mode & 0o111) != (kind == 'executable'):
                report('executable-mode-mismatch', name)
            with path.open('rb') as stream:
                text = check_content(name, read_limit(stream), kind == 'executable')
            if name.endswith('.md') and text is not None:
                docs[name] = markdown_body(text)
        except (OSError, ValueError, RuntimeError):
            report('missing-or-unreadable-input', name)
    check_links(docs, names, directories)
    if errors:
        return 1
    generator = 'scripts/application/generate-go-opcodes.py'
    if generator not in names or subprocess.run([sys.executable, '-I', '-B', ROOT / generator, '--check'],
                                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
        report('invalid-generated-opcodes', 'sdk/go/opcodes_generated.go')
    if errors:
        return 1
    print(f'PASS: publication audit ({len(names)} paths, pinned research archive)')
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, subprocess.SubprocessError):
        sys.exit('unreadable-publication-inventory: .')
