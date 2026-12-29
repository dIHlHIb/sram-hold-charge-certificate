"""One offline build. Never call Lake, install packages, or write to dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import traceback

if not __debug__:
    raise RuntimeError('assertions required')
HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE/'src'))
import bounds
import stop
from device import regenerate

HOLD = 'Windows History Evolution Contact AC'.split()
OWN = 'Cut Pair Numbers Apply Balance Readout Witness'.split()
PIN = 'leanprover/lean4:v4.19.0'


def verify(base):
    receipt = json.loads((HERE/'manifest.json').read_text())
    for root, key in [(HERE,'package'),(base,'project')]:
        for name, digest in receipt[key].items():
            if hashlib.sha256((root/name).read_bytes()).hexdigest() != digest:
                raise ValueError('changed input '+name)
    assert {p.stem for p in (HERE/'lean').glob('*.lean')} == set(OWN)
    assert (HERE/'lean/lean-toolchain').read_text().strip() == PIN
    assert (base/'lean/lean-toolchain').read_text().strip() == PIN


def environment(base, out):
    env = dict(os.environ, LEAN_NUM_THREADS='1', LC_ALL='C', TMPDIR=str(out))
    project = base/'lean/.lake/packages'
    paths = [str(out)]
    if 'MATHLIB_ROOT' in env or (project/'mathlib').is_dir():
        lib = Path(env['MATHLIB_ROOT']).resolve() if 'MATHLIB_ROOT' in env else project/'mathlib'
        assert (lib/'lean-toolchain').read_text().strip() == PIN
        paths.append(str(lib/'.lake/build/lib/lean'))
        deps = lib/'.lake/packages' if (lib/'.lake/packages').is_dir() else lib.parent
        paths.extend(str(p) for p in sorted(deps.glob('*/.lake/build/lib/lean')))
    elif env.get('LEAN_PATH'):
        paths.extend(str(Path(p).resolve()) for p in env['LEAN_PATH'].split(os.pathsep) if p)
    else:
        raise ValueError('Set MATHLIB_ROOT to the built v4.19.0 checkout or supply LEAN_PATH')
    env['LEAN_PATH'] = os.pathsep.join(paths)
    return env


def declarations(source):
    # All local declarations are in explicit namespaces. Fail closed on shortcuts.
    assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|native_decide|'
                         r'ofReduceBool|ofReduceNat|implemented_by|extern)\b', source)
    stack = []
    for line in source.splitlines():
        if line.startswith('namespace '):
            stack.append(line.split()[1])
        if line.startswith('end '):
            assert stack.pop() == line.split()[1]
        m = re.match(r'^(?:@\[simp\] )?(?:theorem|lemma|def) ([^ :(]+)',line)
        if m:
            yield '.'.join(stack+[m[1]])
    assert not stack


def build(base,out,constants):
    lean = os.environ.get('LEAN','lean')
    if os.sep in lean:
        lean = str(Path(lean).resolve())
    env = environment(base,out)
    def invoke(folder,*args):
        proc = subprocess.run([lean,*args],cwd=folder,env=env,text=True,
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if proc.returncode:
            raise RuntimeError(proc.stdout[:4000])
        return proc.stdout
    if 'version 4.19.0,' not in invoke(out,'--version'):
        raise ValueError('Lean 4.19.0 required')
    flags = ['-j1','-DwarningAsError=true']
    names = ['Hold.first_failure','Hold.primitive_deriv_ae']
    for stem in HOLD+OWN:
        folder = (base if stem in HOLD else HERE)/'lean'
        if stem in OWN:
            names.extend(declarations((folder/(stem+'.lean')).read_text()))
        invoke(folder,*flags,'-o',out/(stem+'.olean'),stem+'.lean')
    (out/'Constants.lean').write_text(constants)
    try:
        invoke(out,*flags,'Constants.lean')
    except RuntimeError as error:
        raise ValueError('a constant in Lean differs from src/bounds.py\n'+str(error)) from None
    assert len(set(names)) == len(names) and len(names) >= 50
    audit = 'import Witness\nimport Readout\nset_option format.width 10000\n'
    audit += ''.join('#print axioms '+n+'\n' for n in names)
    (out/'Audit.lean').write_text(audit)
    lines = invoke(out,*flags,'Audit.lean').splitlines()
    if len(lines) != len(names):
        raise ValueError('incomplete axiom report')
    standard = {'propext','Classical.choice','Quot.sound'}
    for name, line in zip(names,lines):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch("'"+re.escape(name)+r"' depends on axioms: \[([^]]+)\]",line)
        if not match or not set(match[1].split(', ')) <= standard:
            raise ValueError('unexpected dependency report '+line)
    return len(names)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--device',nargs=2,metavar=('CARD','NEW_DIRECTORY'))
    parser.add_argument('--records',type=Path,help='locally regenerated binary for the path check')
    args = parser.parse_args()
    base = Path(os.environ.get('SRAM_ROOT',
                HERE.parent if (HERE.parent/'capacity').is_dir() else HERE.parent/'published')).resolve()
    verify(base)
    sys.path.insert(1,str(base/'capacity/src'))
    constants = bounds.constants(bounds.check(base))
    records = args.records
    if args.device:
        assert records is None
        records = regenerate(base,*(Path(a).resolve() for a in args.device))
    stop.check(records)
    out = Path(tempfile.mkdtemp(dir=HERE,prefix='.build-'))
    try:
        count = build(base,out,constants)
    finally:
        for file in out.iterdir():
            if file.is_file():
                file.unlink()
        out.rmdir()
    print(f'Lean 4.19.0, {count} dependency reports, exact comparisons and four-tap dual checked.')
    print('Interval regeneration and path checked.' if args.device else
          'Archived bounds and local path checked.' if records else
          'Archived ports, assuming the stated residual and path bounds.')
    print('VERDICT PASS')


if __name__ == '__main__':
    try:
        main()
    except Exception as error:
        frame = traceback.extract_tb(error.__traceback__)[-1]
        print(f'{type(error).__name__} {error} ({Path(frame.filename).name}:{frame.lineno})',file=sys.stderr)
        print('VERDICT FAIL')
        sys.exit(1)
