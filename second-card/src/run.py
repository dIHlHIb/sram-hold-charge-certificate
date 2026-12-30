"""Replay. Without a card: exact comparisons and Lean. With the card: the device intervals too."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parent
PORTS = 'e241f71515c1e3e73ae03db10f4c3f77db117d540df2b40a80545195e0e6a16e'
LEVELS = '89c8328ac240ba75d6170d47e86976bc2148f34c00e0550cc0458b22b4f9acac'
FLAGS = ['-std=c++17', '-O2', '-fno-fast-math', '-ffp-contract=off']
sys.path[:0] = [str(ROOT/'src'), str(REPO/'capacity/src')]
import derive
import exact
import replay as parent
import tables


def need(ok, why):
    if not ok:
        raise ValueError(why)


def call(*args, cwd=None, code=0, env=None):
    p = subprocess.run([str(a) for a in args], cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    need(p.returncode == code, f'{Path(str(args[0])).name} exited {p.returncode}\n{p.stdout[-1500:]}')
    return p.stdout


def offline(tmp):
    data = (ROOT/'evidence/ports.csv').read_bytes()
    need(hashlib.sha256(data).hexdigest() == PORTS, 'port table digest')
    levels = (ROOT/'evidence/levels.csv').read_bytes()
    need(hashlib.sha256(levels).hexdigest() == LEVELS, 'level table digest')
    text = tables.table(ROOT/'evidence')
    need(text == (ROOT/'evidence/slacks.txt').read_text(), 'slacks.txt differs')
    print('Exact comparisons pass.', *text.splitlines()[-3:], sep='\n', flush=True)
    exact.PORT_DIGEST, exact.DESIGNS = PORTS, [(4, 3104, 745)]
    ports = exact.parse(data)
    need(exact.inputs(ports) == (ROOT/'lean/Inputs.lean').read_text(), 'Inputs.lean differs')
    need(exact.check(ports)[1] == (ROOT/'lean/Agreement.lean').read_text(), 'Agreement.lean differs')
    w, c, j, z = (ROOT/'evidence/ready.txt').read_text().split()[1::2]
    aux = (ROOT/'lean/Auxiliary.lean').read_text()
    for name, value in (('weight', f'{w}/10000'), ('clip', f'{c}/1000'), ('idleCeil', f'{j}/1000000000'),
                        ('potentialWidth', f'{z}/1000000000')):
        need(f'def {name} : Q := {value}\n' in aux, 'Auxiliary.lean differs from ready.txt')
    level = levels.decode('ascii').splitlines()[4].split(',')[-1]
    top, bottom = re.search(r'def negLevel : Q := (\d+)/(\d+)', aux).groups()
    need((int(top), int(bottom)) == float(level).as_integer_ratio(), 'Auxiliary.lean differs from levels.csv')
    lean = os.environ.get('LEAN', 'lean')
    need('version 4.19.0,' in call(lean, '--version'), 'Lean 4.19.0 required')
    out = tmp/'lean'
    out.mkdir()
    env = dict(os.environ, LEAN_PATH=str(out))
    flags = [lean, '-j1', '-DwarningAsError=true']
    said = ''
    for name in 'Rational Inputs Numbers Agreement Auxiliary Axis Slice Cycles Pulse Decision'.split():
        # Three files are the published ones, unchanged.
        folder = REPO/'capacity/lean' if name in ('Rational', 'Axis', 'Slice') else ROOT/'lean'
        code = (folder/(name+'.lean')).read_text()
        need(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|sorryAx)\b', code), 'untrusted Lean text')
        (out/(name+'.lean')).write_text(code)
        said += call(*flags, '-o', name+'.olean', name+'.lean', cwd=out, env=env)
    axioms(said, 'Capacity.transfer', 'Capacity.sameCap', 'Capacity.oldCapExclusion',
           'Capacity.recoveryCheck', 'Capacity.comparisons', 'Capacity.countsOK')
    for cap, k, end in ((3104, 5, 744), (3300, 6, 150)):
        (out/'No.lean').write_text(f'import Numbers\nopen Capacity\nexample : Deficit {cap} {k} ({end}-26) := by '
                                   'unfold Deficit; decide +kernel\n')
        need('false' in call(*flags, 'No.lean', cwd=out, env=env, code=1), 'wrong Lean refusal')
    print('Lean accepts the column arithmetic and refuses both deadlines one ps earlier.', flush=True)
    root = os.environ.get('MATHLIB_ROOT')
    if not root:
        print('MATHLIB_ROOT not set: the conditional hold instance is skipped.')
        return
    root = Path(root).resolve(strict=True)
    libs = [out, root/'.lake/build/lib/lean', *sorted((root/'.lake/packages').glob('*/.lake/build/lib/lean'))]
    env = dict(os.environ, LEAN_PATH=':'.join(map(str, libs)))
    for name in 'Windows History Evolution Contact Tiles AC Hold Checker Hold32'.split():
        folder = ROOT/'lean' if name == 'Hold32' else REPO/'lean'
        (out/(name+'.lean')).write_text((folder/(name+'.lean')).read_text())
        said = call(*flags, '-o', name+'.olean', name+'.lean', cwd=out, env=env)
    axioms(said, 'Hold.hold_32_900')
    print('Lean accepts the conditional hold instance. Its number is a hypothesis there.', flush=True)


def axioms(said, *wanted):
    seen = set()
    for row in said.splitlines():
        m = re.fullmatch(r"'([\w.]+)' depends on axioms: \[(.*)\]", row)
        need(m and set(m[2].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, 'Lean said '+row)
        seen.add(m[1])
    need(set(wanted) <= seen, 'missing theorem')


def device(tmp, card):
    cxx = parent.compiler()
    need(hashlib.sha256(card.read_bytes()).hexdigest() == derive.CARD, 'wrong card file')
    derive.assumptions(card)
    names = ['card.cpp', 'device.h', 'clip.h', 'law.hpp', 'interval.h', 'jet.hpp', 'enclose.hpp']
    read, hold = tmp/'read', tmp/'hold'
    read.mkdir()
    hold.mkdir()
    derive.derive(REPO/'capacity/src', read, names+['column.hpp', 'ports.cpp'])
    derive.derive(REPO/'src', hold, names+['check.cpp', 'proof.hpp', 'start.hpp'])

    def build(name, source, *where):
        call(cxx, *FLAGS, *[x for w in (*where, tmp) for x in ('-I', w)], source, '-o', tmp/name)
        return tmp/name
    call(build('card', read/'card.cpp'), card, tmp/'params.inc')
    parent.check_arithmetic(card, (tmp/'params.inc').read_text())
    print('Card read. Rebuilding the column intervals.', flush=True)
    levels = ROOT/'evidence/levels.csv'
    ports = build('ports', read/'ports.cpp', read)
    said = call(ports, levels, tmp/'ports.csv')
    need(said.endswith('PASS local checks\n'), 'local checks')
    need((tmp/'ports.csv').read_bytes() == (ROOT/'evidence/ports.csv').read_bytes(), 'port table differs')
    print('Port table identical.', flush=True)
    rows = levels.read_text().splitlines()
    face = rows[2].split(',')
    face[2] = face[3]
    rows[2] = ','.join(face)
    (tmp/'bad.csv').write_text('\n'.join(rows)+'\n')
    need(call(ports, tmp/'bad.csv', tmp/'none.csv', code=1).endswith('REFUSED outward drift\n'), 'control')
    said = call(build('idle', ROOT/'src/idle.cpp', read), levels)
    m = re.search(r'weight (\d+) clip (-?\d+) compNano (\d+) widthNano (\d+)', said).groups()
    need('weight %s clip %s rate %s width %s\n' % m == (ROOT/'evidence/ready.txt').read_text(), 'ready table differs')
    print('Ready-row table identical, tightened level refused. Hold search and audit.', flush=True)
    said = call(build('hold1', ROOT/'src/hold.cpp', hold), 900, tmp/'h')
    need(said.endswith('PASS 900 1029\n'), 'hold budget')
    audit = build('audit', REPO/'audit/audit.cpp')
    call(audit, tmp/'h', '1.029')
    call(audit, tmp/'h', '1.03', code=1)
    said = call(build('pulse', ROOT/'src/pulse.cpp', hold), 900)
    low = said.split('V 900 first 1 back_mV 422 mask ')
    need(len(low) == 2 and 'slabs 512 outward_micro_fC 1425275\n' in low[1], 'low-node pulse')
    print('Hold 1.029 fC accepted twice, 1.030 refused, adverse pulse at 1.425275 fC.', flush=True)
    # The separate floating-point programs. They share no transistor or circuit code with the above.
    ind = ROOT/'independent'
    for name in ('column', 'cell'):
        call(cxx, '-std=c++17', '-O3', ind/(name+'.cpp'), '-o', tmp/('i_'+name))
    n = int(os.environ.get('TRACES', '100'))
    need(n > 0, 'TRACES must be positive')
    for rows_, cap, end in ((5, '3.104', 745), (6, '3.300', 151)):
        said = call(tmp/'i_column', 'exit', '.9', '32e-9', card, rows_, cap, end, 0, '.05')
        t = float(re.search(r'leaves 0.70 at (\S+) ps', said)[1])
        need(0 < t < end, 'failure example')
        print(f'Simulated: {rows_} rows at {cap} mA leave the guard at {t:.0f} ps (proved by {end}).', flush=True)
    for cap in ('3.104', '3.300'):
        said = call(tmp/'i_column', 'random', '.9', '32e-9', card, levels, ROOT/'evidence/ports.csv',
                    ROOT/'evidence/ready.txt', cap, '.040', '40', n, os.environ.get('SEED', '1'))
        need(f'traces {n} unfinished 0 with any violation 0\n' in said, 'a simulated trace broke a bound')
    said = call(tmp/'i_cell', '.9', '32e-9', card, tmp/'h.faces', '1.029', 10*n, 10*n, os.environ.get('SEED', '1'))
    need('unfinished 0 crossed half supply 0, left the certified faces 0;' in said, 'a simulated hold trace broke a bound')
    print(f'Simulated: {2*n} column traces and {20*n} hold traces passed the sampled checks.', flush=True)


def main():
    need(sys.flags.optimize == 0 and len(sys.argv) <= 2, 'usage: ./run.sh [32nm_HP.pm]')
    card = Path(sys.argv[1]).resolve(strict=True) if len(sys.argv) == 2 else None
    if os.getpriority(os.PRIO_PROCESS, 0) < 10:
        os.nice(10)
    with tempfile.TemporaryDirectory(prefix='second-card-') as d:
        os.environ.update(TMPDIR=d, CLANG_MODULE_CACHE_PATH=d, LC_ALL='C')
        offline(Path(d))
        if card:
            device(Path(d), card)
        else:
            print('No card given: device intervals not rebuilt.')
    print('VERDICT PASS')


if __name__ == '__main__':
    try:
        main()
    except (Exception, KeyboardInterrupt) as e:
        print('VERDICT FAIL:', e or type(e).__name__)
        sys.exit(1)
