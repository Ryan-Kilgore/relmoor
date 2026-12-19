"""Audit a private snapshot of AgentTurn before publishing its transition rows."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / '.local/core3'
CHECKER = ROOT / 'reference/core3-v1/formalization/core3/check.py'
MODEL = ROOT / 'application/tests/server-formal/AgentTurn.lean'
DRIVER = """
import runpy, sys
from pathlib import Path
checker, lean, packages = map(Path, sys.argv[1:])
main = runpy.run_path(str(checker))['main']
main.__globals__.update(LEAN=lean, PACKAGES=packages)
sys.argv = [str(checker), 'EmitAgentTurn']
main()
"""


def audit(model, destination):
    env = {k: v for k, v in os.environ.items() if k not in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT')}
    lean = TOOLS / 'lean/bin/lean'
    with tempfile.TemporaryDirectory(dir=destination.parent) as tmp:
        stage = Path(tmp)
        source = stage / 'AgentTurn.lean'
        shutil.copyfile(model, source)
        (stage / 'EmitAgentTurn.lean').write_text('''import AgentTurn
open Lean Elab Command in
run_cmd do
  let tag := fun name : String => (name.splitOn ".").getLast!
  for (source, command, kind, to) in AgentTurn.rows do
    logInfo m!"ROW {tag (reprStr source)}|{tag (reprStr command)}|{tag (reprStr kind)}|{tag (reprStr to)}"
  for cancel in [false, true] do
    let some trace := AgentTurn.checkpoints cancel | throwError "disabled fixture action"
    for (action, state) in trace do
      let ordinals := String.intercalate "," (state.openCalls.map toString)
      logInfo m!"STATE {if cancel then "cancel" else "parallel"}|{action}|{tag (reprStr state.phase)}|{state.epoch}|{ordinals}"
''')
        checker = stage / 'check.py'
        shutil.copyfile(CHECKER, checker)
        result = subprocess.run([sys.executable, '-I', '-B', '-c', DRIVER, checker, lean,
                                 TOOLS / 'mathlib-project/.lake/packages'], env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
        print(result.stdout, end='')
        if result.returncode or 'warning:' in result.stdout or not result.stdout.rstrip().endswith(
                'PASS: 2 fresh modules; transitive axiom audit'):
            raise SystemExit('AgentTurn audit failed')
        rows = stage / 'agent-turn.rows'
        edges = [line[4:] for line in result.stdout.splitlines() if line.startswith('ROW ')]
        if not edges or any(edge.count('|') != 3 for edge in edges):
            raise SystemExit('Missing or malformed audited transitions')
        states = [s for s in result.stdout.splitlines() if s.startswith('STATE ')]
        if len(states) != 7 or len(set(edges)) != len(edges):
            raise SystemExit('Incomplete model trace or duplicate edge')
        rows.write_text(''.join(row + '\n' for row in edges + states))
        os.replace(rows, destination)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path)
    parser.add_argument('--model', type=Path, default=MODEL)
    args = parser.parse_args()
    audit(args.model, args.destination)
