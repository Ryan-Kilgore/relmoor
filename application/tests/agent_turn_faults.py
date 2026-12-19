"""Each bad private snapshot must fail its audit before replacing published rows."""
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
model = (root / 'server-formal/AgentTurn.lean').read_text()
with tempfile.TemporaryDirectory() as temp:
    path = Path(temp)
    source, rows = path / 'AgentTurn.lean', path / 'rows'
    rows.write_text('previous successful audit\n')
    for defect, addition, diagnostic in (
            ('warning', 'def badUnused (unused : Nat) : Nat := 0', 'warning'),
            ('shortcut', 'theorem badProof : False := by sorry', 'forbidden proof shortcut'),
            ('axiom', 'theorem badChoice (h : Nonempty Nat) : Nonempty Nat := ⟨Classical.choice h⟩', 'Classical.choice')):
        source.write_text(model + '\n' + addition + '\n')
        p = subprocess.run([sys.executable, '-I', '-B', root / 'audit_agent_turn.py', '--model', source, rows],
                           capture_output=True, text=True)
        if not p.returncode or diagnostic not in (p.stdout + p.stderr) or rows.read_text() != 'previous successful audit\n':
            raise AssertionError(f'{defect} audit failed to reject the expected defect: {p.stdout}{p.stderr}')
        print(f'PASS: {defect} rejected and previous rows preserved')
