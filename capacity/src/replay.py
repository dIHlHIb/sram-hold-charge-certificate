"""Optional interval replay using the reader's separate model card."""
from fractions import Fraction as Q
import hashlib
import math
import os
from pathlib import Path
import re
import subprocess
import sys

from exact import require

FLAGS = ['-std=c++17', '-O2', '-fno-fast-math', '-ffp-contract=off']


def execute(*args, cwd=None):
    p = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    if p.returncode:
        raise RuntimeError(f'{Path(args[0]).name} exited {p.returncode}\n{p.stdout[-2000:]}')
    return p.stdout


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


def compiler():
    if sys.platform == 'darwin':
        developer = Path(execute('xcode-select', '-p').strip())
        sdk = developer/'Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk'
        os.environ.setdefault('SDKROOT', str(sdk if sdk.is_dir() else developer/'SDKs/MacOSX.sdk'))
        binary = developer/'Toolchains/XcodeDefault.xctoolchain/usr/bin/clang++'
        return os.environ.get('CXX', binary if binary.is_file() else developer/'usr/bin/clang++')
    return os.environ.get('CXX', 'c++')


def replay(out, card, manifest):
    require(hashlib.sha256(card.read_bytes()).hexdigest() in (manifest['card_sha256'], 'c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410'),
            'wrong card digest')
    require(FLAGS == manifest['compile'], 'compiler flags')
    cxx = compiler()
    execute(cxx, *FLAGS, 'src/card.cpp', '-o', out/'card')
    params = out/'params.inc'
    response = execute(out/'card', card, params)
    require(response == f"card values accepted (digest {manifest['value_digest']})\n", 'reader')
    check_arithmetic(card, params.read_text())
    execute(cxx, *FLAGS, '-I', out, 'src/ports.cpp', '-o', out/'ports')
    levels = Path('evidence/levels.csv')
    coverage = execute(out/'ports', levels, out/'ports.csv')
    require((out/'ports.csv').read_bytes() == Path('evidence/ports.csv').read_bytes(),
            'regenerated port receipt differs')
    # Tightening the initial L charge face by one recovery step must fail.
    rows = levels.read_text().splitlines()
    face = rows[2].split(',')
    face[2] = face[3]
    rows[2] = ','.join(face)
    (out/'bad.csv').write_text('\n'.join(rows)+'\n')
    p = subprocess.run([out/'ports', out/'bad.csv', out/'unexpected.csv'],
                       capture_output=True, text=True)
    require(p.returncode == 1 and p.stdout.endswith('REFUSED outward drift\n')
            and not (out/'unexpected.csv').exists(), 'outward drift control')
    return coverage+'Identical port receipt. Expected refusal follows.\n'+\
        '\n'.join(p.stdout.splitlines()[-2:])+'\n'
