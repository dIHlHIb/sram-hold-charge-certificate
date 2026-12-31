"""Replay a fixed certificate. All build products live in one disposable directory."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction as Q

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'src'), str(ROOT/'audit')]
from timing import agreement, check, lean_inputs, load_contract, require

FLAGS = ['-std=c++17', '-O2', '-fno-fast-math', '-ffp-contract=off']
LEVELS = Path('evidence/levels.csv')
CONTRACT = Path('contract.def')
MODULES = ['Rational', 'Inputs', 'History', 'Numbers', 'Agreement', 'Signal', 'Recovery', 'Cycles']


def sha(data):
    return hashlib.sha256(data).hexdigest()


def verify(manifest, card):
    require(manifest['format'] == 1 and manifest['compile'] == FLAGS, 'manifest version or flags')
    require(sha(card.read_bytes()) in (manifest['card_sha256'], 'c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410'), 'wrong PTM input')
    files = manifest['files']
    required = {'contract.def', 'PROOF.md', 'README.md', 'LICENSE', 'run.sh'}
    for folder, extensions in [('src', {'.py','.cpp','.hpp','.h'}), ('audit',{'.py'}),
                               ('lean',{'.lean'}), ('evidence',{'.txt','.csv'})]:
        required.update(str(p) for p in Path(folder).iterdir() if p.suffix in extensions)
    require(set(files) == required, 'incomplete manifest')
    require(not Path('src/params.inc').exists(), 'unexpected generated parameter header')
    for name, digest in files.items():
        require(sha(Path(name).read_bytes()) == digest, f'manifest mismatch in {name}')


def execute(*args, cwd=None):
    p = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       text=True, check=False)
    if p.returncode:
        raise RuntimeError(f'{Path(args[0]).name} exited {p.returncode}\n{p.stdout[-2000:]}')
    return p.stdout


def build(out, name):
    execute(os.environ.get('CXX', 'c++'), *FLAGS, '-I'+str(out),
            'src/'+name+'.cpp', '-o', out/name)


def check_arithmetic(card, header):
    # Bound series tails and check every decimal recovered by the card reader.
    def tail(x, k):
        return 2*x**k/k/(1-x*x)
    x = Q(1,3)
    s = sum(2*x**j/j for j in range(1,48,2))
    require(Q(float.fromhex('0x1.62e42fefa39eep-1')) < s < s+tail(x,49)
            < Q(float.fromhex('0x1.62e42fefa39f0p-1')), 'ln2')
    require(2*Q(.35)**17/math.factorial(17) < Q(1e-21) and
            tail(Q(.18),27) < Q(1e-20) and Q(.051)**17/17 < Q(1e-22), 'series')
    tables = []
    for record in re.split(r'(?im)^\.model\s+',card.read_text())[1:]:
        table = {}
        for name, val in re.findall(r'(\w+)\s*=\s*([^\s]+)',record.lower()):
            require(name not in table or table[name] == Q(val), 'conflicting inputs')
            table[name] = Q(val)
        tables.append(table)
    items = re.findall(r'B (\w+)=dec\(nmos\?([^:]+):([^)]+)\);',header)
    require(len(items) == len(header.splitlines())-1 == 81 and len(tables) == 2, 'parameter count')
    for name, *values in items:
        for tab, val in zip(tables, values):
            v = float(val)
            require(math.nextafter(v,-math.inf) < tab[name] < math.nextafter(v,math.inf)
                    and v == float(tab[name]), 'parameter enclosure')


def lean(out, spec, timing):
    tool = os.environ.get('LEAN','lean')
    require('version 4.19.0,' in execute(tool,'--version'), 'Lean 4.19.0 required')
    os.environ['LEAN_PATH'] = str(out)
    (out/'Inputs.lean').write_text(lean_inputs(spec))
    (out/'Agreement.lean').write_text(agreement(timing))
    log = ''
    for module in MODULES:
        file = module+'.lean'
        if module not in ('Inputs','Agreement'):
            shutil.copyfile(Path('lean',file),out/file)
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',
                              (out/file).read_text()), 'untrusted Lean declaration')
        log += execute(tool,'-j1','-DwarningAsError=true','-o',module+'.olean',file,cwd=out)
    seen = set()
    for line in log.splitlines():
        decl, deps = re.fullmatch(r"'Read\.([\w.]+)' depends on axioms: \[(.*)\]",line).groups()
        require(set(deps.split(', ')) <= {'propext','Classical.choice','Quot.sound'}, 'axiom set')
        seen.add(decl)
    require(seen == {'budgetBounds','checked','agreement','through22','Recovery.voltage','spacing','repeated','certificate','forever'},
            'missing Lean audit')
    compare('lean',log)


def compare(label, text):
    require(text.encode() == Path('evidence',label+'.txt').read_bytes(), label+' replay mismatch')


def simulator(requested, path=None):
    if requested and not shutil.which('ngspice',path=path):
        raise ValueError('--paired requires ngspice')


def negatives(out, receipt):
    def refuse(levels, contract, why):
        dest = out/'invalid.receipt'
        p = subprocess.run([out/'column',levels,contract,dest],capture_output=True,text=True)
        require(p.returncode == 1 and p.stdout.endswith('REFUSED '+why+'\n')
                and not dest.exists(), 'negative control '+why)
        return p.stdout
    other = out/'other.def'
    other.write_bytes(receipt.replace(b'readMix,mA,0.569',b'readMix,mA,0.568'))
    log = refuse(LEVELS, other, 'contract mismatch')
    try:
        load_contract(other.read_bytes())
    except ValueError as error:
        require(str(error)=='contract mismatch', 'incorrect receipt rejection')
        log += 'Timing rejected the changed receipt.\n'
    else:
        raise ValueError('timing accepted wrong receipt')
    try:
        simulator(True,os.devnull)
    except ValueError as error:
        log += str(error)+'\n'
    else:
        raise ValueError('paired mode accepted missing simulator')
    rows = LEVELS.read_text().splitlines()
    face = rows[2].split(',')
    face[2] = face[3]
    rows[2] = ','.join(face)
    changed = out/'changed.csv'
    changed.write_text('\n'.join(rows)+'\n')
    log += '\n'.join(refuse(changed, CONTRACT, 'outward drift').splitlines()[-2:])+'\n'
    compare('negative',log)


def replay(out, card):
    manifest = json.loads(Path('manifest.json').read_text())
    verify(manifest,card)
    print('Inputs and manifest verified. Recomputing enclosures.',flush=True)
    build(out,'card')
    params = out/'params.inc'
    accepted = execute(out/'card',card,params)
    require(accepted == f"card values accepted (digest {manifest['value_digest']})\n",'card reader')
    check_arithmetic(card,params.read_text())
    build(out,'column')
    receipt = out/'receipt'
    coverage = execute(out/'column',LEVELS,CONTRACT,receipt)
    compare('coverage',coverage)
    spec = load_contract(receipt.read_bytes())
    timing = check(spec)
    compare('timing',timing)
    print('Coverage and exact bounds verified. Checking Lean and negative controls.',flush=True)
    lean(out,spec,timing)
    negatives(out,receipt.read_bytes())
    verify(manifest,card)


class Options(argparse.ArgumentParser):
    def error(self,message):
        raise ValueError(message)


def main():
    cli = Options(description=__doc__)
    cli.add_argument('card',type=Path)
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument('--paired',action='store_true',help='require the ngspice comparisons')
    modes.add_argument('--proof-only',action='store_true',help='default, no simulation')
    args = cli.parse_args()
    simulator(args.paired)
    card = args.card.resolve(strict=True)
    os.chdir(ROOT)
    os.umask(0o077)
    if hasattr(os,'getpriority') and os.getpriority(os.PRIO_PROCESS,0) < 10:
        os.nice(10)
    for key in ['OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS']:
        os.environ[key]='1'
    os.environ['LC_ALL']='C'
    with tempfile.TemporaryDirectory(dir=ROOT,prefix='.build-') as directory:
        os.environ['TMPDIR']=directory
        replay(Path(directory),card)
        print('Proof checks complete.',flush=True)
        if args.paired:
            from paired import experiment
            experiment(card)
            print('Simulation complete, 32 pairs and two repeat runs.')
        else:
            print('Simulation not requested.')
    print('VERDICT PASS')


if __name__ == '__main__':
    try:
        main()
    except (Exception,KeyboardInterrupt) as error:
        print('VERDICT FAIL —',str(error) or type(error).__name__,flush=True)
        sys.exit(1)
