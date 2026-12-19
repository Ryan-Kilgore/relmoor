"""Run the supplementary choice-free Lean probes and bounded TLC cross-checks."""
import argparse
from collections import defaultdict
import csv
from dataclasses import dataclass
from difflib import SequenceMatcher
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PREFIX = 'formalization/core3'
ARCHIVE = ROOT / 'toolchain/application/core3-v1.1.tar.gz'
CORPUS_PIN = '09cde6fb071899bcdbc5b46b1decdef1b65391bd8822ba146ce86cc6d636288b'
JAR = ROOT / '.local/model-tools/tla2tools.jar'
FIELDS = ('id', 'anchors', 'model', 'boundary', 'runtime', 'expected')
# The release ledger includes prose-only premise forks. This ID inventory is
# independent of both result producers and the theorem-name census.
SUFFIXES = {
    'M1': 'guarded-nonstart prior-attempt weak-launch-guard public-counterexample live-readback '
          'quiescent-readback-control authoritative-stop',
    'M2': 'live-loss fence-retrospective drain-retrospective fence-future authoritative-negative '
          'atomic-journal coverage-gap no-quiescence split-append retired-fact retired-redeem',
    'M3': 'local-cert peer-rank-drop supply-bound restoring-rely offer-not-supply',
    'M4': 'disjoint-commutation two-residuals observation-conflict whole-resource-conflict selective-drain',
    'M5': 'reached-handoff-cut no-definite-resolution unknown-safely-discharges definite-guess-unsafe '
          'ack-suffix-only transferred-rank',
    'M6': 'live-and-offer paired-refinement once-and-retained-permit fresh-cancel cancel-persists late-cancel '
          'eviction-no-emit crash-clears-volatile stale-wrap-threshold unpromised-alias unfenced-post-eviction '
          'unfenced-duplicate evicted-public-belief',
}
IDS = {f'{family.lower()}-{suffix}': family for family, suffixes in SUFFIXES.items() for suffix in suffixes.split()}
NEW = {'DurableLoss', 'Handoff', 'NegativeEvidence', 'ResidualScopes', 'RetentionWindow',
       'RetentionWindowExamples', 'RetentionWindowSafety', 'SharedRank'}
CHANGED = {'PublicEvidence', 'SplitWinnerRefinement'}
INHERITED = {'CrashReadbackRace:quiescent_definite', 'BoundedTags:threshold'}
RUNTIME_GATES = set("""
    preflight-no-launch spawn-no-pid cancel-before-launch exit-after-effect lost-journal live-loss-pair
    live-journal-loss cancel-replacement-loss cancel-after-effect journal-coverage-gap journal-output-gap
    handoff-live-journal journal-split-append handoff-stale-attachment addressed-supply residual-two-pending
    residual-read residual-selective-drain residual-whole-shell substrate-prior-attempt substrate-readback-race
    substrate-authoritative-join substrate-retired-receipt
""".split())
DECLARATION = re.compile(r'^(?:theorem|lemma) ([^\s:{(]+)', re.M)
TOKEN = re.compile(r'[a-z][a-z0-9-]*\Z')
RESULT_LINE = re.compile(r'^CORE3_(FINDING|PAIRED) ([a-z][a-z0-9-]*) (.+)$')


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def extract(archive, directory):
    if digest(archive) != CORPUS_PIN:
        raise ValueError('corpus archive SHA-256 mismatch')
    with tarfile.open(archive, 'r:gz') as tar:
        members = tar.getmembers()
        seen = {}
        for member in members:
            path = member.name.split('/')
            ancestor = member.name in ('formalization', PREFIX) and member.isdir()
            child = (len(path) > 2 and path[:2] == PREFIX.split('/') and
                     member.type in (tarfile.DIRTYPE, tarfile.REGTYPE, tarfile.AREGTYPE))
            if (not (ancestor or child) or any(part in ('', '.', '..') or '\\' in part for part in path)
                    or member.name in seen):
                raise ValueError(f'rejected corpus member {member.name!r}')
            seen[member.name] = member.isdir()
        for path in seen:
            pieces = path.split('/')
            for end in range(1, len(pieces)):
                if not seen.get('/'.join(pieces[:end])):
                    raise ValueError(f'missing regular directory ancestor of {path!r}')
        tar.extractall(directory, members=members, filter='data')
    return directory / PREFIX


def census(corpus, frozen):
    old = {p.stem: p for p in frozen.glob('*.lean')}
    new = {p.stem: p for p in corpus.glob('*.lean')}
    if old.keys() - new.keys() or new.keys() - old.keys() != NEW:
        raise ValueError('unexpected v1.1 added/removed Lean modules')
    changed = {name for name in old if old[name].read_bytes() != new[name].read_bytes()}
    if changed != CHANGED:
        raise ValueError(f'unexpected v1.1 changed modules: {sorted(changed)}')
    anchors = []
    for name in sorted(NEW | CHANGED):
        text = new[name].read_text()
        if name in CHANGED:
            before, after = old[name].read_text().splitlines(), text.splitlines()
            text = '\n'.join(line for tag, _, _, start, end in
                             SequenceMatcher(None, before, after, autojunk=False).get_opcodes()
                             if tag in ('insert', 'replace') for line in after[start:end])
        anchors.extend(f'{name}:{bare}' for bare in DECLARATION.findall(text))
    if len(anchors) != 76 or len(set(anchors)) != 76:
        raise ValueError(f'expected 76 distinct release anchors, found {len(set(anchors))}/{len(anchors)}')
    return set(anchors)


def json_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f'duplicate JSON key {key!r}')
        result[key] = value
    return result


def invalid_constant(value):
    raise ValueError(f'not a JSON value: {value}')


def decode_json(text):
    return json.loads(text, object_pairs_hook=json_object, parse_constant=invalid_constant)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'), allow_nan=False)


def exact_keys(label, observed, wanted):
    actual, expected = set(observed), set(wanted)
    if actual != expected:
        raise ValueError(f'{label}: missing={sorted(expected - actual)} extra={sorted(actual - expected)}')


@dataclass(frozen=True)
class Finding:
    id: str
    model: str
    boundary: str
    runtime: tuple[str, ...]
    expected: dict


def catalog(lines, release):
    reader = csv.DictReader(lines, delimiter='\t', quoting=csv.QUOTE_NONE)
    if tuple(reader.fieldnames or ()) != FIELDS:
        raise ValueError(f'expected ledger columns {FIELDS}')
    findings, used = {}, set()
    for row in reader:
        if None in row or None in row.values():
            raise ValueError(f'ledger line {reader.line_num}: wrong number of columns')
        case = row['id']
        if case in findings or row['model'] != IDS.get(case):
            raise ValueError(f'ledger line {reader.line_num}: duplicate case or invalid family for {case!r}')
        anchors = row['anchors'].split(';')
        if len(set(anchors)) != len(anchors):
            raise ValueError(f'{case}: duplicate Lean anchor')
        for anchor in anchors:
            if anchor not in release | INHERITED:
                raise ValueError(f'{case}: stale anchor {anchor!r}')
        used.update(anchors)
        boundary = row['boundary']
        runtime = () if row['runtime'] == '-' else tuple(row['runtime'].split(','))
        if boundary not in ('application', 'substrate-fixture', 'application+substrate-fixture', 'source-only'):
            raise ValueError(f'{case}: invalid boundary {boundary!r}')
        unknown = set(runtime) - RUNTIME_GATES
        if unknown:
            raise ValueError(f'{case}: unknown runtime gates {sorted(unknown)}')
        if (len(set(runtime)) != len(runtime)
                or {'substrate-fixture' if gate.startswith('substrate-') else 'application' for gate in runtime}
                != (set() if boundary == 'source-only' else set(boundary.split('+')))):
            raise ValueError(f'{case}: runtime gates do not match {boundary}')
        expected = decode_json(row['expected'])
        if not isinstance(expected, dict) or not expected:
            raise ValueError(f'{case}: expected a nonempty discriminator object')
        findings[case] = Finding(case, row['model'], boundary, runtime, expected)
    exact_keys('ledger findings', findings, IDS)
    missing = (release | INHERITED) - used
    if missing:
        raise ValueError(f'missing Lean anchors: {", ".join(sorted(missing))}')
    return findings


def compare_paired(family, key, source, model):
    for side, rows in (('Lean', source), ('TLC', model)):
        if (not isinstance(rows, list) or not rows or any(type(row) is not int for row in rows)
                or any(a >= b for a, b in zip(rows, rows[1:]))):
            raise ValueError(f'{family} {key}: {side} paired rows must be nonempty, sorted, distinct integers')
    if source != model:
        s, m = set(source), set(model)
        raise ValueError(f'{family} {key}: exact paired edge mismatch; '
                         f'Lean-only={sorted(s-m)[:8]}, TLC-only={sorted(m-s)[:8]}')


def compare(finding, lean, tlc):
    expected = canonical(finding.expected)
    source, model = canonical(lean), canonical(tlc)
    if source != expected or model != expected:
        raise ValueError(f'{finding.id}: mismatch; expected={expected}; Lean={source}; TLC={model}')


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


# TLC prints tuples/records rather than JSON. Do not equate strings or natural
# numbers with Booleans, even though Python set equality would do so.
TLA_TOKEN = re.compile(r'\s*(<<|>>|\|->|:>|@@|[\[\]{},()]|"(?:[^"\\]|\\.)*"|-?\d+|[A-Za-z_]\w*)')


def tla_value(text):
    if text == 'TRUE':
        return True
    if text == 'FALSE':
        return False
    if text.isdecimal():
        return int(text)
    if text.startswith('"'):
        return decode_json(text)
    tokens = []
    end = 0
    while end < len(text):
        match = TLA_TOKEN.match(text, end)
        if not match:
            raise ValueError(f'unsupported TLC value: {text!r}')
        tokens.append(match[1])
        end = match.end()
    i = 0

    def consume():
        nonlocal i
        if i == len(tokens):
            raise ValueError(f'incomplete TLC value: {text!r}')
        token = tokens[i]
        i += 1
        return token

    def parse():
        token = consume()
        if token in ('<<', '[', '{'):
            values = []
            closer = {'<<': '>>', '[': ']', '{': '}'}[token]
            while i < len(tokens) and tokens[i] != closer:
                if values and consume() != ',':
                    raise ValueError(f'expected comma: {text!r}')
                if token == '[':
                    key = consume()
                    if consume() != '|->':
                        raise ValueError(f'expected record field: {text!r}')
                    values.append((key, parse()))
                else:
                    values.append(parse())
            if consume() != closer:
                raise ValueError(f'incomplete TLC collection: {text!r}')
            return json_object(values) if token == '[' else values
        if token in ('TRUE', 'FALSE'):
            return token == 'TRUE'
        if token.lstrip('-').isdecimal():
            return int(token)
        if token.startswith('"'):
            return decode_json(token)
        raise ValueError(f'unexpected TLC token {token!r}: {text!r}')

    value = parse()
    if i != len(tokens):
        raise ValueError(f'extra tokens in TLC value: {text!r}')
    return value


class DotLabels:
    """Unwrap TLC's pretty-printed records, keeping top-level field boundaries."""
    def __init__(self, path):
        self.path = path

    def read_text(self):
        return re.sub(r'(?<!\\)\\n +(?=\w|[}\]])', ' ', self.path.read_text())


class Graph:
    def __init__(self, path, decoder):
        nodes, self.edges, self.initial = decoder(DotLabels(path))
        self.nodes = {node: {k: tla_value(v) for k, v in fields.items()} for node, fields in nodes.items()}
        if any('obs' not in fields for fields in self.nodes.values()):
            raise ValueError(f'{path}: missing destination observations')
        self.out = {node: [] for node in self.nodes}
        for source, destination, action in self.edges:
            self.out[source].append((destination, action))
        self.queries = []

    def endpoints(self, word, starts=None, *, metadata=None):
        histories = {node: [node] for node in ([self.initial] if starts is None else sorted(set(starts)))}
        if not histories:
            raise ValueError('path query cannot start from an empty cut')
        starts = list(histories)
        word = list(word)
        if not word:
            raise ValueError('expected a nonempty action/reply query')
        if metadata is not None and len(word) != 1:
            raise ValueError('last-edge metadata requires a single action/reply pair')
        for action, reply in word:
            wanted = canonical(reply)
            next_cut = {}
            for source, path in histories.items():
                for destination, label in self.out[source]:
                    state = self.nodes[destination]
                    if (action == label and wanted == canonical(state['obs'])
                            and all(canonical(state[k]) == canonical(v) for k, v in (metadata or {}).items())):
                        next_cut.setdefault(destination, [*path, destination])
            histories = next_cut
        self.queries.append(dict(word=word, metadata=metadata, starts=starts, paths=list(histories.values())))
        return set(histories)


CHECKER = '''
import importlib.util
from pathlib import Path
import sys
checker, lean, packages = sys.argv[1:]
spec = importlib.util.spec_from_file_location("release_core3_check", checker)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
module.LEAN = Path(lean)
module.PACKAGES = Path(packages)
sys.argv = [checker, "Core3FindingDriver"]
module.main()
'''

# Lean.Json itself transitively uses Classical.choice. Conversion happens
# only in the elaborator, not in the audited executable finding declarations.
DRIVER = '''
open Lean Elab Command in
run_cmd do
  let rec json (fuel : Nat) (x : FindingValue) : Except String Json :=
    match fuel with
    | 0 => .error "finding value exceeds JSON depth bound"
    | n+1 => match x with
      | .null => pure .null
      | .bool b => pure (.bool b)
      | .str s => pure (.str s)
      | .num i => pure (.num ⟨i, 0⟩)
      | .arr xs => return .arr (← xs.mapM (json n)).toArray
      | .obj xs =>
        return Json.mkObj (← xs.mapM fun (k,v) => do pure (k, ← json n v))
  let emit := fun tag id value =>
    match json 64 value with
    | .ok v => logInfo m!"CORE3_{tag} {id} {v.compress}"
    | .error e => throwError "{e}"
'''


def invoke(command, log, seconds, cwd):
    command = list(map(str, command))
    with log.open('w') as output:
        print('$ ' + shlex.join(command), file=output, flush=True)
        with subprocess.Popen(command, cwd=cwd, stdout=output, stderr=subprocess.STDOUT,
                              start_new_session=True) as process:
            try:
                result = process.wait(timeout=seconds)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
                raise ValueError(f'{log.name}: timeout ({seconds}s)') from None
    if result:
        raise ValueError(f'{log.name}: exit {result}; see raw log')


def lean_cases(family, corpus, spec, lean, packages, directory):
    namespace = f'Core3Finding{family}'
    driver = corpus / 'Core3FindingDriver.lean'
    probe = corpus / f'{namespace}.lean'
    carrier = corpus / 'Core3FindingValue.lean'
    if probe.exists() or driver.exists() or carrier.exists():
        raise ValueError(f'{family}: probe would overwrite a release module')
    paired = getattr(spec, 'paired', None) is not None
    text = (f'import {namespace}\nimport Lean.Data.Json\n' + DRIVER
            + f'  for (id, value) in {namespace}.cases do\n    emit "FINDING" id value\n')
    if paired:
        text += f'  for (id, value) in {namespace}.paired do\n    emit "PAIRED" id value\n'
    shutil.copyfile(HERE / 'FindingValue.lean', carrier)
    shutil.copyfile(HERE / f'{family}.lean', probe)
    log = directory / 'lean.log'
    try:
        with driver.open('x') as f:
            f.write(text)
        invoke([sys.executable, '-I', '-B', '-c', CHECKER, corpus / 'check.py', lean, packages],
               log, 600, directory)
    finally:
        driver.unlink(missing_ok=True)
        probe.unlink()
        carrier.unlink()
    rowsets = {'FINDING': {}, 'PAIRED': {}}
    complete = False
    with log.open() as lines:
        for line in lines:
            if 'warning:' in line:
                raise ValueError(f'{family}: unexpected Lean warning')
            if re.fullmatch(r'PASS: \d+ fresh modules; transitive axiom audit\n', line):
                complete = True
            match = RESULT_LINE.fullmatch(line.rstrip('\n'))
            if match:
                kind, case, value = match.groups()
                if case in rowsets[kind]:
                    raise ValueError(f'{family}: duplicate Lean {kind} output {case}')
                rowsets[kind][case] = decode_json(value)
            elif line.startswith(('CORE3_FINDING', 'CORE3_PAIRED')):
                raise ValueError(f'{family}: malformed Lean result marker')
    if not complete:
        raise ValueError(f'{family}: missing kernel audit completion')
    return rowsets['FINDING'], rowsets['PAIRED']


def tlc_graphs(family, spec, java, directory):
    decoder = load_module('frozen_tlc_graph', ROOT / 'models/tla/compare_lean.py').graph
    name = f'Finding{family}'
    graphs = {}
    for label, (constants, invariants) in spec.VARIANTS.items():
        if not TOKEN.fullmatch(label):
            raise ValueError(f'{family}: invalid model variant {label!r}')
        variant = directory / label
        variant.mkdir()
        source = variant / f'{name}.tla'
        config = variant / f'{name}.cfg'
        shutil.copyfile(HERE / 'models' / source.name, source)
        config.write_text('INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n'
                          + ''.join(f'CONSTANT {key} = {value}\n' for key, value in constants.items())
                          + ''.join(f'INVARIANT {invariant}\n' for invariant in invariants))
        log = variant / 'tlc.log'
        dot = variant / 'graph.dot'
        invoke([java, '-Xmx512m', '-XX:+UseParallelGC', '-cp', JAR, 'tlc2.TLC', '-workers', 1, '-seed', 1,
                '-fp', 0, '-metadir', variant / 'states', '-dump', 'dot,actionlabels', dot,
                '-config', config, source], log, 120, variant)
        if 'Model checking completed. No error has been found.' not in log.read_text():
            raise ValueError(f'{label}: TLC did not report exhaustive checking')
        graphs[label] = Graph(dot, decoder)
    if not graphs:
        raise ValueError(f'{family}: no TLC variants')
    return graphs


def verify(findings, selected, corpus, lean, packages, java, directory):
    families = defaultdict(list)
    for case, row in findings.items():
        families[row.model].append(case)
    failed = False
    with (directory / 'gates.tsv').open('w') as receipt:
        def record(*columns):
            line = '\t'.join(str(x).replace('\t', ' ').replace('\n', ' ') for x in columns)
            print(line, flush=True)
            print(line, file=receipt, flush=True)

        record('gate', 'status', 'exit', 'log', 'reason')
        for family, ids in families.items():
            if selected and selected not in ids:
                continue
            chosen = [selected] if selected else ids
            family_dir = directory / family
            family_dir.mkdir()
            inputs = [HERE / 'findings.tsv', HERE / 'run.py', HERE / 'FindingValue.lean', HERE / f'{family}.lean',
                      HERE / f'{family.lower()}.py', HERE / 'models' / f'Finding{family}.tla',
                      ARCHIVE, JAR]
            graphs = {}
            failure = None
            try:
                (family_dir / 'inputs.sha256').write_text(
                    ''.join(f'{digest(path)}  {path.relative_to(ROOT)}\n' for path in inputs))
                spec = load_module(f'finding_{family}', HERE / f'{family.lower()}.py')
                lean_results, lean_paired = lean_cases(family, corpus, spec, lean, packages, family_dir)
                exact_keys(f'{family} Lean results', lean_results, ids)
                graphs = tlc_graphs(family, spec, java, family_dir)
                observed = spec.observe(graphs)
                exact_keys(f'{family} TLC results', observed, ids)
                model_paired = spec.paired(graphs) if hasattr(spec, 'paired') else {}
                exact_keys(f'{family} paired envelopes', model_paired, lean_paired)
                for key, rows in model_paired.items():
                    compare_paired(family, key, lean_paired[key], rows)
            except (AssertionError, AttributeError, KeyError, OSError, SyntaxError, TypeError, ValueError) as error:
                failure = f'{family}: {type(error).__name__}: {error}'
                (family_dir / 'failure.log').write_text(failure + '\n')
            finally:
                for label, graph in graphs.items():
                    path = family_dir / label / 'queries.json'
                    path.write_text(canonical(graph.queries) + '\n')
            for case in chosen:
                row = findings[case]
                problem = failure
                if problem is None:
                    text = f'Lean={canonical(lean_results[case])}\nTLC={canonical(observed[case])}\n'
                    try:
                        compare(row, lean_results[case], observed[case])
                    except ValueError as error:
                        problem = str(error)
                else:
                    text = ''
                if problem:
                    failed = True
                    text += problem + '\n'
                log = f'{case}.log'
                (directory / log).write_text(text)
                record(case, 'FAIL' if problem else 'PASS', 1 if problem else 0, log,
                       problem or f'{family} source and bounded model agree')
    return int(failed)


def main():
    if len(sys.argv) == 3 and sys.argv[1] == '--check-id':
        if sys.argv[2] not in IDS:
            print(f'unknown finding ID: {sys.argv[2]}', file=sys.stderr)
            return 2
        return 0
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('lean', type=Path)
    parser.add_argument('packages', type=Path)
    parser.add_argument('java', type=Path)
    parser.add_argument('--case', choices=IDS)
    args = parser.parse_args()
    base = ROOT / '.local/application/verification'
    base.mkdir(parents=True, exist_ok=True)
    directory = Path(tempfile.mkdtemp(prefix='findings.', dir=base))
    print(f'Finding logs: {directory.relative_to(ROOT)}', file=sys.stderr, flush=True)
    try:
        with tempfile.TemporaryDirectory(prefix='findings-corpus.') as temporary:
            corpus = extract(ARCHIVE, Path(temporary))
            release = census(corpus, ROOT / 'reference/core3-v1' / PREFIX)
            with (HERE / 'findings.tsv').open(newline='') as ledger:
                findings = catalog(ledger, release)
            print(f'Validated {len(findings)} findings and {len(release)} release anchors', file=sys.stderr)
            return verify(findings, args.case, corpus, args.lean, args.packages, args.java, directory)
    except (OSError, ValueError, tarfile.TarError) as error:
        message = f'FAIL: {error}'
        (directory / 'failure.log').write_text(message + '\n')
        print(message, file=sys.stderr)
        return 1


if __name__ == '__main__':
    sys.exit(main())
