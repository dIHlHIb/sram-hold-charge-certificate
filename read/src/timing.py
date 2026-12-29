"""Exact consequences of the replayed contract. All voltages here are in V."""
from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path
import re
from types import SimpleNamespace


def require(ok, what):
    if not ok:
        raise ValueError(what)


def load_contract(receipt):
    raw = Path('contract.def').read_bytes()
    require(receipt == raw, 'contract mismatch')
    values = {}
    for row in raw.decode('ascii').splitlines():
        key, unit, value = re.fullmatch(
            r'VALUE\(([a-zA-Z]+),(count|ratio|V|mV|mA|fC|fF|ps|mS),(-?[0-9]+(?:\.[0-9]+)?)\)', row
        ).groups()
        require(key not in values, 'duplicate key')
        values[key] = Q(value)
    require(values['version'] == 1, 'version')
    return SimpleNamespace(**values)


def decay(x):
    require(x >= 0, 'Taylor argument')
    y = Q(1)
    for k in range(24, 0, -1):
        y = 1 + x*y/k
    return 1/y


def check(c):
    log = []
    def record(label, v, target, upper=False):
        require(v < target if upper else v > target, label)
        # Directed display in mV to six places, using only integers.
        d = (ceil if upper else floor)(v*10**9)
        sign = '-' if d < 0 else ''
        mv = f'{sign}{abs(d)//10**6}.{abs(d)%10**6:06}'
        log.append(f"{label} {'<=' if upper else '>='} {mv} mV    ({v} V)")

    n, T, D, r = c.rows-1, c.flightEnd, c.plateauEnd, c.riseBy
    windows = lambda t: ceil(t/c.window)
    B, L, R = c.nodeBudget, c.lineBudget, c.release
    a, leak = c.highMax, n*c.idleMax
    e = n*c.crossReady*(2*c.readyDev)
    span = c.evalQMax-c.lowQMin
    zspan = c.zMax-c.zMin
    cmin, cmax = c.capMin+n*c.slopeMin, c.capMax+n*c.slopeMax
    require(0 < cmin <= cmax and c.lowQMin <= c.highQMin and
            c.startQMax <= c.evalQMax and c.evalQMax-c.startQMin <= c.riseCharge and
            c.flatQHigh+c.highFall <= c.startQMin and
            0 < r < 29 < 35 < D < T and c.readyBy <= c.recharge, 'domain')
    # Evaluation includes the falling edge.
    J = e+L*windows(T)
    H = R+((a+leak)*T+c.riseCharge+J)/cmin
    low = R+((c.mixMax+leak)*T+c.baseAlpha*(c.zMax+c.readyZ+B*windows(T))
             + c.riseCharge+J)/cmin
    up = R+(span+a*T+J)/cmin
    record('H flight', H, 1-c.highFloor/1000, True)
    record('L flight', low, 1-c.lowFloor/1000, True)
    record('overshoot', up, c.lineTop/1000-1, True)

    def coarse(s, horizon):
        j = L*windows(horizon)+e
        u = c.mixMin*(s-r)-c.baseAlpha*(zspan+B*windows(horizon-r))-span-j
        v = (a+leak)*horizon-c.highFall+j
        require(min(u, v) > 0, 'coarse sign')
        return u/cmax-v/cmin-2*R
    record('original 35 (44 ps accounting)', coarse(35,T), Q('0.052018'))
    record('plateau only 34', coarse(34,D), Q('0.050890'))
    record('plateau only 35', coarse(35,D), Q('0.054045'))

    # Backward comparison and last-zero alternatives.
    floor_v = 1-H-c.weak-(span+L*windows(D)+e)/cmin
    record('weak prefix bL', floor_v, c.prefixFloor/1000)
    suffix = B*windows(D-r)
    require(c.readyZ < c.crossingZ and c.zMin+(29-r)*c.restore-suffix > 0
            and c.window*c.restore-suffix > 0 and c.highMax <= c.idleMix, 'endpoint')
    small, big = c.capMin+n*c.senseMin, c.capMax+n*c.senseMax
    require(0 < small <= big and c.readMix/big > (a+n*c.idleMix)/small, 'slope')

    def refined(s, w, target):
        j = w*L+e
        l = c.readMix*(s-r)-c.readAlpha*(c.crossingZ+B+w*B)+c.readQL-c.startQMax-j
        h = a*s+n*(c.idleMix*s+c.idleAlpha*(2*c.readyZ+B*w))+c.readQH-c.startQMin+j
        require(min(l,h)>0, 'refined signs')
        record(f'refined {s}, {w} windows', min(c.weak,l/big-h/small-2*R), Q(target))
    require(windows(30)==3 and windows(D)==4, 'split')
    refined(29, 3, '0.050322')
    refined(30, 4, '0.052226')
    refined(35, 4, '0.069205')

    # Opposite pattern. Drop favorable bias terms only through the rising edge.
    require(0 < c.delay < r < 22 <= D and c.lineBias*c.window <= L
            and c.nodeBias*c.window <= B, 'example')
    cap = c.capMax+n*c.slopeMin
    first = c.idleMax*c.delay+c.lowMax*(r-c.delay)
    pre = first+(n+1)*a*r+2*e+c.evalQMax-c.startQMin+c.startQMax-c.highQMin
    record('example through 10', pre/cap-2*R, Q('0.05'), True)
    def early(t):
        l = (first+c.slowMix*(t-r)+c.slowAlpha*(zspan-c.nodeBias*(t-r))
             + n*a*t+e-c.lineBias*t+c.slowQL-c.startQMin)
        h = c.startQMax-c.slowQH+a*t+e-c.lineBias*t
        require(min(l,h)>0, 'early signs')
        return (l+h)/cap-2*R
    require(early(r)<early(22), 'early slope')
    record('example through 22', early(22), Q('0.049990'), True)

    # Fixed external capacitance on each line at both endpoints.
    cf = c.capMin+c.rows*c.slopeMin
    rho = (c.capMin+c.rows*c.slopeMax)/cf
    rate = c.conductance/(c.capMax+c.rows*c.slopeMax)
    err = n*c.crossReady*c.readyDev+c.crossRecover*c.recoverDev
    pulse = L/(1-decay(rate*c.window))
    common = (2*err+pulse)/cf
    tail = common+(leak+c.recoverMax)/rate/cf
    down, over = rho*max(H,low), rho*up
    record('idle drop', down+tail, 1-c.lowFloor/1000, True)
    record('idle excess', over+common, c.lineTop/1000-1, True)
    factor = decay(rate*c.recharge)
    record('next release', max(down*factor+tail,over*factor+common), min(R,Q('0.002619')), True)
    return '\n'.join(log)+'\n'


def lean_inputs(c):
    data = ['import Rational', 'namespace Read']
    for key, q in vars(c).items():
        data.append(f'def {key} : Q := ({q.numerator} : Q) / {q.denominator}')
    return '\n'.join(data+['end Read', ''])


def agreement(log):
    """Ask the kernel to verify every reported Python fraction with Lean's formulas."""
    expr = ['hDown', 'lDown', 'overshoot', 'coarse 35 flightEnd 5', 'coarse 34 plateauEnd 4',
            'coarse 35 plateauEnd 4', 'back', 'score 29 3', 'score 30 4', 'score 35 4',
            'before', 'early 22', 'down 1', 'up 1', 'down factor']
    rows = log.splitlines()
    require(len(rows) == len(expr), 'timing result count')
    goals = []
    for line, lhs in zip(rows,expr):
        v = Q(line.rsplit('(',1)[1].removesuffix(' V)'))
        goals.append(f'({lhs} = ({v.numerator} : Q) / {v.denominator})')
    return ('import Numbers\nnamespace Read\nset_option maxRecDepth 8192\n'
            'set_option maxHeartbeats 4000000\ntheorem agreement :\n  ' +
            ' ∧\n  '.join(goals) + ' := by decide +kernel\n#print axioms agreement\nend Read\n')
