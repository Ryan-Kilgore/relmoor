"""Fresh, offline Lean build. Optional module arguments check just their dependency closure."""
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
LEAN = Path('/home/ryan/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean')
PACKAGES = ROOT.parent / 'toolchain/mathlib-project/.lake/packages'
REV = '56a005855ea17e0b0958f73ec801ae140b0a1679'
# Inspect kernel declarations introduced in this module, including generated helpers.
AUDIT = '''
open Lean in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for (decl, _) in env.constants.map₂.toList do
    for ax in ← collectAxioms decl do
      unless #[``propext, ``Quot.sound].contains ax do
        throwError "{decl} uses forbidden axiom {ax}"
    n := n + 1
  logInfo m!"kernel audit: {n} declarations"
'''


def main():
    clean = {k: v for k, v in os.environ.items() if k not in ('GIT_DIR', 'GIT_WORK_TREE')}
    rev = subprocess.check_output(['git', '-C', PACKAGES / 'mathlib', 'rev-parse', 'HEAD'],
                                  env=clean, text=True).strip()
    if rev != REV:
        raise SystemExit(f'unexpected Mathlib revision: {rev}')
    files = {p.stem: p.read_text() for p in ROOT.glob('*.lean')}
    nested = [p.relative_to(ROOT) for p in ROOT.rglob('*.lean') if p.parent != ROOT]
    if nested:
        raise SystemExit(f'unrecognized module layout: {nested}')
    deps, external = {}, {}
    for name, src in files.items():
        imports = re.findall(r'^import\s+([^\n]+)', src, re.M)
        mods = [mod for line in imports for mod in line.split()]
        external[name] = set(mods) - files.keys()
        deps[name] = set(mods) & files.keys()
    wanted = set(sys.argv[1:] or files.keys())
    for name in reversed(tuple(TopologicalSorter(deps).static_order())):
        if name in wanted:
            wanted.update(deps[name])
    if not wanted or not wanted <= files.keys():
        raise SystemExit(f'unknown or empty module selection: {wanted - files.keys()}')
    with TemporaryDirectory(prefix='core3-') as tmp:
        libs = [str(p) for p in sorted(PACKAGES.glob('*/.lake/build/lib/lean'))]
        env = dict(clean, LEAN_PATH=os.pathsep.join([tmp, *libs]))
        for name in TopologicalSorter(deps).static_order():
            if name not in wanted:
                continue
            if any(not m.startswith(('Mathlib.', 'Lean.')) for m in external[name]):
                raise SystemExit(f'{name}: non-project import: {external[name]}')
            if re.search(r'\b(sorry|admit|native_decide|sorryAx)\b', files[name]):
                raise SystemExit(f'{name}: forbidden proof shortcut')
            if re.search(r'(?m)^\s*(?:noncomputable|unsafe|partial|axiom|constant)\b'
                         r'|@\[[^\]]*\b(?:extern|implemented_by)\b', files[name]):
                raise SystemExit(f'{name}: non-executable declaration or external oracle')
            src = 'import Lean.Elab.Command\nimport Lean.Util.CollectAxioms\n' + files[name] + AUDIT
            (Path(tmp) / f'{name}.lean').write_text(src)
            print(name, flush=True)
            subprocess.run([LEAN, '-o', f'{name}.olean', f'{name}.lean'], cwd=tmp,
                           env=env, check=True)
    print(f'PASS: {len(wanted)} fresh modules; transitive axiom audit')


if __name__ == '__main__':
    main()
