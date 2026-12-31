"""Exact evaluation of every charge comparison from the exported port table.
Written separately from the generator of the Lean inputs. Fractions only."""
import csv
from fractions import Fraction as F
from math import factorial


def load(folder):
    with (folder/'ports.csv').open() as f:
        ports = {r['quantity']: (F(int(r['lower_nano']), 10**9), F(int(r['upper_nano']), 10**9))
                 for r in csv.DictReader(f)}
    with (folder/'levels.csv').open() as f:
        rows = list(csv.reader(f))
    assert [float(x) for x in rows[4][:2]] == [0, -1]
    weight, clip, rate, width = map(int, (folder/'ready.txt').read_text().split()[1::2])
    ready = dict(a=F(weight, 10**4), c=F(clip, 1000), J=F(rate, 10**9), w=F(width, 10**9),
                 K=F(float(rows[4][-1])))
    assert 0 <= ready['a'] <= 1 and ready['c'] >= -ready['K']
    assert ready['a']*(ready['c']+F('.05')+ready['K']) <= ready['w']
    return ports, ready


def exp_upper(x):
    """Upper bound of exp(-x), x >= 0."""
    return 1/sum(x**i/F(factorial(i)) for i in range(25))


def comparisons(ports, ready, k, sense=50, rest=24, keeper=F('.04'), G=40):
    p = ports
    lo = lambda *n: min(p[x][0] for x in n)
    hi = lambda *n: max(p[x][1] for x in n)
    mag = lambda *n: max(max(-p[x][0], p[x][1]) for x in n)
    span = lambda x: p[x][1]-p[x][0]
    co = lambda x: F(round(p[x][0]), 1000)
    both = lambda s: (s.replace('*', 'H'), s.replace('*', 'L'))
    n, J, w = 64-k, ready['J'], ready['w']
    ai = mag(*both('ready_*'))*mag(*both('idle_*_ds'))
    ar = mag(*both('recovery_*'))*mag(*both('rec_*_ds'))
    d0, d1 = lo(*both('idle_*_dd')), hi(*both('idle_*_dd'))
    r0, r1 = lo(*both('rec_*_dd')), hi(*both('rec_*_dd'))
    R, reverse = hi(*both('rec_*_I')), min(0, lo('IH', 'IL'))
    cost = lambda a, b: a*span('zL')+b*span('zH')
    end, low, high = F('.1')+2*n*ai, 90+n*d0, 110+n*d1
    swing = hi('QH', 'QL')-lo('QH', 'QL')
    a, b = co('load_a'), co('load_b')
    need = k*max(p['load'][1]+(a+b)*F('.005'), p['IH'][1])+n*hi(*both('idle_*_I'))+F('.01')
    room = F('.14')*low-k*(swing+cost(a, b)+(a+b)*F('.05'))-end
    a, b = co('fast_a'), co('fast_b')
    force = k*(p['fast'][0]+(a+b)*F('.005'))+n*lo(*both('idle_*_I'))+F('.01')
    reserve = F('.4')*(90+n*d1)+k*(span('QL')+cost(a, b))+2*n*ai
    a, b = co('signal_a'), co('signal_b')
    drive = p['signal'][0]-(a+b)*F('.005')
    against = F('.07')-(k-1)*reverse
    kick = k*(hi('QH', 'QL')-lo('above930_QH', 'above930_QL'))+end
    c0, c1 = low+k*r0, high+k*r1
    lam, err = G/c1, n*ai+k*ar
    back = (F('.29')*c1*exp_upper(lam*rest)+2*err+64*w+64*J/lam
            + k*(R-J)*exp_upper(lam*(rest-16))/lam+F('.1')/(1-exp_upper(10*lam)))/c0
    return dict(
        need_mA=need, force_mA=force, reserve_fC=reserve, floor_fC=room,
        off_mA=F('3.6')-n*hi(*both('idle_*_I'))-k*R-F('.01'), off_fC=F('.01')*c0-F('.1')-2*err,
        quiet_mA=keeper-F('.01')-n*J-k*p['IH'][1],
        quiet_fC=F('.02')*low-end-n*w-k*(p['plateau_QH'][1]-p['at990_QH'][0]),
        signal_fC=drive*(sense-10)-against*sense-cost(a, b)-(a+b)*F('.05')-kick-F('.073')*high,
        rise_mA=min(p['plateau_IL'][0], drive)-against, rise_fC=F('.04')*low-kick,
        upper_mA=keeper-F('.01')+k*reverse, upper_fC=F('.08')*low-k*swing-end,
        return_mV=3-1000*back)


def deadline(row, cap):
    gap = row['force_mA']-cap
    return None if gap <= 0 else int(26+row['reserve_fC']//gap+1)


def table(folder):
    ports, ready = load(folder)
    for side in 'HL':
        for phase in ('selected', 'ready', 'recovery'):
            assert max(map(abs, ports[f'{phase}_{side}'])) < F('.35')
    rows = {k: comparisons(ports, ready, k) for k in range(1, 7)}
    def display(key, v):
        x = v*10**6
        n = -(-x//1) if key in ('need_mA','reserve_fC') else x//1
        return ('-' if n < 0 else '') + f'{abs(n)//10**6}.{abs(n)%10**6:06d}'
    out = ['Slack of each sufficient comparison at 50 ps, 24 ps, 40 uA, 40 mS. Positive passes. Need and reserve rounded up, force and slacks down.']
    out.append('rows '+' '.join(rows[1]))
    for k, r in rows.items():
        out.append(f'{k} '+' '.join(display(name, v) for name, v in r.items()))
    for cap, held, lost, end in (('3.104', 4, 5, 745), ('3.300', 4, 6, 151)):
        for k in range(1, held+1):
            r = rows[k]
            assert r['need_mA'] < F(cap)
            assert all(v > 0 for v in r.values())
        assert deadline(rows[lost], F(cap)) == end
        out.append(f'cap {cap} mA: 1-{held} rows pass every comparison, {lost} rows are forced out by {end} ps')
    assert deadline(rows[5], F('3.300')) is None
    assert comparisons(ports, ready, 4, sense=49)['signal_fC'] < 0
    assert comparisons(ports, ready, 4, rest=23)['return_mV'] < 0
    out.append('49 ps misses the signal comparison and 23 ps the return comparison at four rows.')
    return '\n'.join(out)+'\n'
