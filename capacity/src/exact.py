"""Read the interval receipt and independently evaluate the two charge tests."""
import csv
from fractions import Fraction as Q
import hashlib
import io
import re

PORT_DIGEST = 'dcb7455d2571746913bbc1b5d771e72c5e0f3106e8548617b61194e7dcfc1755'
DESIGNS = [(4, 3300, 434), (8, 6213, 10450)]
FIELDS = {
    'V': 'ready_H ready_L recovery_H recovery_L selected_H selected_L',
    'mA': 'idle_H_I idle_L_I rec_H_I rec_L_I IH IL load fast signal plateau_IL',
    'fC': 'QH QL zH zL plateau_QH at990_QH above930_QH above930_QL',
    'fF': 'idle_H_dd idle_L_dd idle_H_ds idle_L_ds rec_H_dd rec_L_dd rec_H_ds rec_L_ds',
    'per1000': 'load_a load_b fast_a fast_b signal_a signal_b',
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def parse(payload):
    rows = csv.reader(io.StringIO(payload.decode('ascii')))
    require(next(rows) == ['quantity', 'unit', 'lower_nano', 'upper_nano'], 'header')
    table = {}
    for key, unit, lo, hi in rows:
        require(key not in table and re.fullmatch('[a-zA-Z0-9_]+', key), 'quantity')
        a, b = Q(int(lo), 10**9), Q(int(hi), 10**9)
        require(a <= b, 'empty interval')
        table[key] = unit, a, b
    ports = {}
    for unit, keys in FIELDS.items():
        for key in keys.split():
            actual, a, b = table[key]
            require(unit == actual, 'unit mismatch')
            if unit == 'per1000':
                v = round(a)
                require(0 <= v <= 1000 and v-1 < a <= v <= b < v+1, 'coefficient')
            ports[key] = a, b
    require(hashlib.sha256(payload).hexdigest() == PORT_DIGEST, 'port digest')
    return ports


def inputs(ports):
    lines = ['import Rational', '', '-- Exact endpoints of the port export, in the named units.',
             'namespace Capacity.Port']
    for unit, keys in FIELDS.items():
        lines.append('-- '+unit)
        for key in keys.split():
            for tag, q in zip(('Lo', 'Hi'), ports[key]):
                lines.append(f'def {key}{tag} : Q := ({int(q*10**9)}) / 1000000000')
    return '\n'.join(lines + ['end Capacity.Port', ''])


def bounds(p, k):
    def union(fmt):
        boxes = [p[fmt.replace('*', side)] for side in 'HL']
        return min(x[0] for x in boxes), max(x[1] for x in boxes)

    def width(pair):
        return pair[1]-pair[0]

    def magnitude(pair):
        return max(map(abs, pair))

    def support(name):
        a, b = [Q(round(p[name+'_'+key][0]), 1000) for key in 'ab']
        return (a+b)*Q('.005'), a*width(p['zL'])+b*width(p['zH'])

    n = 64-k
    low, high = union('idle_*_I')
    c, d = union('idle_*_dd')
    error = 2*n*magnitude(union('ready_*'))*magnitude(union('idle_*_ds'))
    rate, cost = support('load')
    fast, reserve = support('fast')
    need = k*max(p['load'][1]+rate, p['IH'][1])+n*high+Q('.01')
    burst = k*(width(union('Q*'))+cost+10*rate)+Q('.10')+error
    room = Q('.14')*(90+n*c)
    sustained = k*(p['fast'][0]+fast)+n*low+Q('.01')
    bank = Q('.40')*(90+n*d)+k*(width(p['QL'])+reserve)+error
    off_need = n*high+k*union('rec_*_I')[1]+Q('.01')
    off_burst = error+2*k*magnitude(union('recovery_*'))*magnitude(union('rec_*_ds'))+Q('.1')
    off_room = Q('.01')*(90+n*c+k*union('rec_*_dd')[0])
    return need, burst, room, sustained, bank, off_need, off_burst, off_room


def ticks(q):
    v = q*10**18
    require(v.denominator == 1 and v >= 0, 'inexact scaling')
    return int(v)


def decimal(q):
    whole, rem = divmod(ticks(q), 10**18)
    return f'{whole}.{rem:018d}'.rstrip('0').rstrip('.')


def check(p):
    log = ['k   U_mA   burst_fC   headroom_fC   L_mA   reserve_fC   off_mA   offBurst_fC   offRoom_fC']
    lean = ['import Numbers', '', '-- Generated from independent Fraction arithmetic.',
            'namespace Capacity']
    for k in range(1, 10):
        values = bounds(p, k)
        log.append(' '.join([str(k), *map(decimal, values)]))
        tests = [f'{name} {k} = {ticks(x)}' for name, x in
                 zip(('need', 'burst', 'room', 'sustained', 'bank', 'offNeed', 'offBurst', 'offRoom'), values)]
        lean.append(f'theorem match{k} :\n    ' + ' ∧\n    '.join(tests) +
                    ' := by decide +kernel')
    for k, peak, deadline in DESIGNS:
        m = Q(peak, 1000)
        for i in range(1, k+1):
            need, burst, room, _, _, restore, transient, space = bounds(p, i)
            require(restore < Q('3.6') and transient < space, 'idle floor')
            require(m > need and burst < room, 'floor')
        _, _, _, rate, bank, *_ = bounds(p, k+1)
        gap = rate-m
        require(gap > 0 and 27 + bank//gap == deadline, 'deadline')
        extra = gap*(deadline-26)-bank
        require(extra > 0 and extra <= gap, 'deadline neighbors')
        log.append(f'{peak} uA, rows 1..{k} pass, guard fails for {k+1} unanimous rows '
                   f'under sustained drive to {deadline} ps, excess {decimal(extra)} fC')
        lean.append(f'#print axioms match{k+1}')
    return '\n'.join(log)+'\n', '\n'.join(lean+['end Capacity', ''])


def margins(p):
    """Check the other comparisons on the actual schedule, including controls."""
    def endpoints(pattern):
        h, l = [p[pattern.replace('*', side)] for side in 'HL']
        return min(h[0], l[0]), max(h[1], l[1])

    def mag(pattern):
        return max(map(abs, endpoints(pattern)))

    def decay(x):
        total = term = Q(1)
        for i in range(1, 25):
            term *= x/i
            total += term
        return 1/total

    signal = [Q(round(p['signal_'+name][0]), 1000) for name in 'ab']
    width = sum(w*(p['z'+key][1] - p['z'+key][0]) for w, key in zip(signal, 'LH'))
    drive = p['signal'][0] - sum(signal)*Q('.005')
    reverse = min(0, p['IH'][0], p['IL'][0])
    idle_lo, idle_hi = endpoints('idle_*_dd')
    rec_lo, rec_hi = endpoints('rec_*_dd')
    qi, qj = endpoints('Q*')
    ai = mag('ready_*')*mag('idle_*_ds')
    ar = mag('recovery_*')*mag('rec_*_ds')
    imax = endpoints('idle_*_I')[1]
    selected = max(p['load'][1]+sum(Q(round(p['load_'+name][0]), 1000)
                                   for name in 'ab')*Q('.005'), p['IH'][1])

    def at(k, sense, rest):
        n = 64-k
        cmin, cmax = 90+n*idle_lo, 110+n*idle_hi
        fixed = Q('.1')+2*n*ai
        opposing = Q('.07')-(k-1)*reverse
        rebound = k*(qj-endpoints('above930_Q*')[0])+fixed
        c0, c1 = cmin+k*rec_lo, cmax+k*rec_hi
        lam = 40/c1
        leak = n*mag('idle_*_I')+k*mag('rec_*_I')
        error = (Q('.29')*c1*decay(lam*rest)+2*(n*ai+k*ar)+leak/lam
                 +Q('.1')/(1-decay(lam*10)))/c0
        return dict(upper_mA=Q('.03')+k*reverse, upper_fC=Q('.08')*cmin-k*(qj-qi)-fixed,
                    quiet_mA=Q('.03')-k*p['IH'][1]-n*imax,
                    quiet_fC=Q('.02')*cmin-k*(p['plateau_QH'][1]-p['at990_QH'][0])-fixed,
                    rise_mA=p['plateau_IL'][0]-opposing, rise_fC=Q('.04')*cmin-rebound,
                    signal_mA=drive-opposing,
                    signal_fC=drive*(sense-10)-opposing*sense-width-sum(signal)*Q('.05')
                              -rebound-Q('.073')*cmax, release_mV=1000*(Q('.003')-error))

    def floor_text(x):
        n = x*10**9//1
        return ('-' if n<0 else '')+f'{abs(n)//10**9}.{abs(n)%10**9:09d}'

    rows = ['Residuals at S=50 ps, P=24 ps, G=40 mS. Positive passes. '
            'Residuals rounded down. See charges.txt for both floor tests.']
    for k in range(1, 10):
        guard = at(k, 50, 24)
        if k == 1:
            rows.append('k '+' '.join(guard)+' rejected')
        failures = [name for name, value in guard.items() if value <= 0]
        require(failures == ([] if k <= 8 else ['signal_fC', 'release_mV']), 'schedule')
        rows.append(f'{k} '+' '.join(floor_text(x) for x in guard.values())
                    +' '+(','.join(failures) or '-'))
    for k, peak, _ in DESIGNS:
        j = k+1
        need, burst, room, _, _, off, transient, space = bounds(p, j)
        mixed = need-selected+p['IH'][1]
        sense, rest = (50, 24) if j == 5 else (51, 25)
        require(mixed < Q(peak, 1000) < need and burst < room and off < Q('3.6')
                and transient < space and min(at(j, sense, rest).values()) > 0, 'mixed case')
        rows.append(f'{j} rows, at least one H on each line, U={decimal(mixed)} mA. '
                    f'Other comparisons pass at S={sense}, P={rest}.')
    require(at(8, 49, 24)['signal_fC'] < 0 and at(8, 50, 23)['release_mV'] < 0, 'schedule controls')
    rows.append('At eight rows S=49 fails the signal test and P=23 fails the return test.')
    return '\n'.join(rows)+'\n'
