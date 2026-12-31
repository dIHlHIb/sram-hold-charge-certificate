#!/usr/bin/env python3
"""Check the numerical claims of paper.tex with only the Python standard library.

Check against the original repositories as well with --sources READ_ROOT WRITE_ROOT.
See README.md for scope. No downloads, external programs or file writes.
"""
import argparse
import csv
import hashlib
import json
import math
import re
from decimal import Decimal
from fractions import Fraction as F
from itertools import product
from pathlib import Path

if not __debug__:
    raise SystemExit("Use ordinary Python without -O")
ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
SOURCE_PIN = "cb36de0a4ff49f8e9896735338084b2abf07490cdc491003601e39f6ca8a5660"
PDF_PIN = "d559ff2629f38b2927143bd506be03f51e923539e84c1d775a33bc3ecb78fe04"
TEXT_PIN = "9e80a247596245cdd2e08a41d7969c5609b210e882ba5413c47e42c67daab3b6"


def digest(b):
    return hashlib.sha256(b).hexdigest()


def sources(roots):
    b = (DATA / 'sources.json').read_bytes()
    assert digest(b) == SOURCE_PIN, 'source index'
    doc = json.loads(b)
    if roots:
        roots = dict(zip("HW", roots))
    for name, expected in doc['files'].items():
        local = (DATA / Path(name).name).read_bytes()
        # This edition prints sufficient percentages. The upstream pin still
        # authenticates the original snapshot in --sources mode.
        margin = name == 'W/margins/results/margins.csv'
        coverage = Path(name).name == 'coverage.txt'
        current = 'b6a5f97a4ca1a53e0a224695f31bededfefc3ad7d663aa5343e8edc3a31f05b4' if margin else '407f9c43cb0334fd14fd25b4f3c1c82e46ad5103583222d3b85397addae24f7a' if coverage else expected
        assert digest(local) == current, name
        if roots:
            upstream = (roots[name[0]] / name[2:]).read_bytes()
            if upstream == local:
                continue
            assert digest(upstream) == expected, name
            if coverage:
                # Both editions pinned. Recheck the storage input below.
                continue
            if margin:
                a, b = (list(csv.reader(data.decode().splitlines())) for data in (local, upstream))
                assert a[0] == b[0]
                for x, y in zip(a[1:], b[1:], strict=True):
                    assert x[:2]+x[3:] == y[:2]+y[3:], name
            else:
                assert upstream == local, name
    if roots:
        companion = {
            'W/PROOF.md': 'e07d8032d0a192bb3ed63ae88932737fb34ac6994f2010a3a884921bcb54b759',
            'W/margins/PROOF.md': '7ec4407e71e62c767bf6b563cc5ef020dc7c28be1b33e8c6f9f797357fa25483',
            'W/margins/margins.py': '4db0a0443b375f959515b861103569b489c09697642e73d41d312811f41e6219',
        }
        for name, basis in doc['sources'].items():
            b = (roots[name[0]] / name[2:]).read_bytes()
            assert digest(b) in (basis['sha256'], companion.get(name)), name
            lines = b.decode().splitlines()
            for phrase, n in basis['anchors'].items():
                assert phrase in lines[n-1], (name, n)
        print("Verified original or revised file digests and all cited contract anchors")
    return doc


def nums(s):
    return tuple(map(F, s.split()))


def dec(x, n):
    """Truncation of a nonnegative fraction, never rounded to nearest."""
    a, b = divmod(x * 10**n // 1, 10**n)
    return f"{a}.{b:0{n}d}"


def exp_upper(x):
    assert x >= 0
    return 1 / sum(F(x)**j / math.factorial(j) for j in range(25))


def rows(name):
    return list(csv.reader((DATA / name).read_text().splitlines()))[1:]


def span(ab):
    return ab[1]-ab[0]


def inputs():
    p = {k: (F(int(a), 10**9), F(int(b), 10**9)) for k, _, a, b in rows('ports.csv')}
    assert len(p) == 46
    for k, _, a, b in rows("residual.csv"):
        p[k] = F(a), F(b)
    for tag, a, b in [('load', 514, 166), ('fast', 516, 116), ('signal', 522, 0)]:
        for suffix, n in zip('_a _b'.split(), [a, b]):
            lo, hi = p[tag+suffix]
            assert lo <= n <= hi and hi-lo < 1
    assert p['load'][1] == p['I_at_clip'][1] == F('.769066387')
    assert p['signal'][0] == F('.531360803')
    assert p['zL'] == nums('-.370557001 1.191350479')
    assert p['load'][1]+F('.005')*F('.68') < F('.772467')
    assert p['signal'][0]-F('.005')*F('.522') > F('.52875')
    assert F('.522')*(span(p['zL'])+F('.05')) < F('.842')
    assert span(p['qH']) == F('.38') and span(p['qL']) <= F('.452')
    assert p['qH'][1]-p['qH_plat'][1] == F('.277')
    assert span(p['qL_plat']) < F('.166') and span(p['qH_plat']) == F('.103')
    assert p['IL'][1] < F('1.335178') and p['IL'][0] >= 0
    assert p['plateau_IL'][0] > F('.201355')
    assert -p['IH'][0] < F('.000507') and p['IH'][1] < F('.000001')
    for kind in ['idle','rec']:
        for side in 'HL':
            i, j = p[f'{kind}_{side}_dd']
            assert F('.7977') <= i <= j <= F('.8623')
            a, b = p[f'{kind}_{side}_I']
            assert 0 <= a <= b <= F('.000402' if kind == 'idle' else '.0022121')
    for phase in ['selected','ready','recovery']:
        assert max(abs(v) for s in 'HL' for v in p[phase+'_'+s]) < F('.35')
    # The probe implication is an input, not derived from the ports table.
    assert F('.660347221') < F('.6604')
    lev = rows('levels.csv')
    assert len(lev) == 32
    levels = {}
    for x, y, *v in lev:
        assert abs(F(x))+abs(F(y)) == 1 and len(v) == 17
        # Published binary64 levels. Recover their exact binary values.
        z = [F.from_float(float(i)) for i in v]
        assert all(a >= b for a, b in zip(z,z[1:]))
        levels[F(x), F(y)] = z
    assert len(levels) == 32
    assert F('.514')*levels[0,-1][0]+F('.166')*levels[-1,0][0] < F('.218076')
    assert sum(nums('.452 .6604 .034 .218076')) < F('1.365')
    coverage = (DATA/'coverage.txt').read_text()
    assert 'PASS local checks' in coverage and 'fast records 467 a=516/1000 b=116/1000' in coverage
    speed = {'selected':0, 'ready':0}
    for j in range(16):
        speed['idle '+str(j)] = max(z[j]-z[j+1] for z in levels.values())
    limits = []
    for tag, rate in speed.items():
        value, = re.findall('^'+tag+r'\s+kept .*? min_margin (\S+)', coverage, re.M)
        rounded = format(float(value), '.8g')
        d = F(rounded)-F(10)**(Decimal(rounded).adjusted()-7)
        assert d <= F(value)
        assert d > 0
        limits.append((d/(d+F('.005')+rate),tag))
    assert min(limits)[1] == 'idle 2'
    return p, min(limits)[0]


def protocol():
    a,b = nums('.7977 .8623')
    def match(left, right):
        c = min(left,right)+32*a
        return c >= 70 and max(left,right)+32*b <= min(G*c,TOP)
    # Equal-load test is affine. Opposite changes are on the same line.
    assert match(45,45) and match(55,55) and not match(45,55)
    assert 50+32*b == F('77.5936') and 50+32*a == F('75.5264')
    room = G*(50+32*a)-(50+32*b)
    assert room == F('.576224') and match(50,50+room)
    assert F('.28') < room/(1+G) < F('.29')
    assert 10 <= 80 <= 84 and 84+4 == 88 and 88+40 == 128
    assert 40*(1-F('.7024')) == F('11.904')
    assert min(F('.970493')-F('.950'), F('.950')-F('.929300'))*1000 == F('20.493')
    assert (F('.970493')-F('.929300'))*1000 == F('41.193')
    assert (F('.970493')-F('.97'))*1000 == F('.493')
    assert (F('.97')-F('.95'))*1000 == (F('.95')-F('.93'))*1000 == 20
    # Alternating arctan brackets and Machin's identity for pi.
    def atan(x,n):
        return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n))
    lower = 16*atan(F(1,5),6)-4*atan(F(1,239),7)
    upper = 16*atan(F(1,5),7)-4*atan(F(1,239),6)
    assert F('79.55') < 1000/(4*upper) < 1000/(4*lower) < F('79.65')
    assert F('3.300')*80==264
    assert F('3.25')/F('.04') == F('81.25')
    assert F('.05')/10 == F('.005') and F('.10')/10 == F('.01')


G, TOP, RM, I, IDLE, REV = nums('1.035 82.6 .020 1.335178 .000402 .000507')
SPLITS = [(i,j) for i in range(5) for j in range(5) if 1 <= i+j <= 4]


def guards():
    """Rebuild the last-excursion and pair comparisons at all load corners."""
    assert 72*F('.055000001')*F('.000037665') <= F('.00016')
    assert 2*(32*F('.055000001')*F('.000037665')+
              4*F('.235000001')*F('.000226152')) <= F('.00058')
    L = 4*F('.772467')+68*IDLE+F('.01')
    assert L == F('3.127204') and L+F('.05') <= F('3.178')
    mu = F('3.3')-L
    assert 4*I+68*IDLE+F('.06') < F('5.43') < 70*(F('.15')-F('.0045'))
    assert 4*F('1.365')+F('.10032') == F('5.56032')
    for i,j in SPLITS:
        def peak(k):
            return k*I+(36-k)*IDLE
        def gap(x,y):
            return max(F('.009'), RM*(G*max(x,y)+min(x,y))/(G+1))
        d = gap(F('3.31')+i*REV,peak(j))
        e = gap(j*REV,peak(i)+F('.06'))
        x,y = F('.10016')+F('.452')*i, F('.00016')+F('.452')*j
        assert d < F('.087') and e < F('.0551') and (x+y)/70 < F('.0273')
        a,b,v,w,r,cap,need = nums('.0885 .035 .1143 .0363 3.178 .757486 .823680'
                                  if j==4 else '.0815 .0552 .1009 .0825 5.430 1.407612 2.251680')
        assert d+x/70 <= a and e+y/70 <= b and a > G*b
        assert d+(x+y)/70 <= v and e+(x+y)/70 <= w
        if j == 4:
            assert 70*(a-G*b) == F('3.65925') > r
        slope = F('81.25')*r/140
        assert r/140 < F('.04') and slope > mu
        assert (slope-mu)**2/(2*slope) < cap < need
        z = F('.297')-F('.15')
        assert z == F('.147')
        def low(x):
            return min(x,G*x)
        assert 70*min(low(z-a)+low(z-v),z+low(z-w-a))-F('5.56032') == need

    assert 70*(F('.12')-G*(F('.087')+F('.0551')+F('.0273')-F('.12'))) == F('4.82097')
    assert F('3.31')+4*REV == F('3.312028') < F('4.82097')
    assert F('.06')+4*REV == F('.062028')
    assert (F('.52875')-F('.062028'))*(80-12)-F('.942') == F('30.795096')
    z = F('1.053636')-F('.9293')
    assert TOP*(2*z+F('.1143'))+F('.00032')+4*F('.166') == F('30.6458072')
    assert F('30.6458072') < F('30.795096')
    assert 32*IDLE+4*F('.0022121') == F('.0217124')
    assert F('.0217124')+40*F('.000005') < F('.022')
    assert 40*F('.0015') == F('.060') and F('.022')+F('.01')-F('.060') == -F('.028')
    assert TOP*F('.16') < 22 and TOP*F('.16')*(1+18*RM) < 18
    for c,R in product((70,TOP),(0,RM)):
        def test(left,right,u,v):
            assert u+v < 0
            d = G*(left+right)/2
            w = (R*(v-u)+(left-right)/c)/2
            assert d/(G*c)-right/c-w-u*R == -(u+v)*R/2
            return w,(d+left)/c,(d+right)/c
        w,x,y = test(*nums('.10058 .00058 -.028 .022'))
        assert w > 0 and max(x,w+y) < F('.002185')
        assert F('.297')+F('.002185') < F('.30') and F('.055')+F('.002185') < F('.10')
        for start,t,ceiling in [('.295',40,'.004175'),('.297',40,'.004179'),('.297',39,'.0045')]:
            v = F(start)*exp_upper(F('.16')*t)
            assert F('.0015')+max(x+v,w+y+(1+18*R)*v) < F(ceiling)
        for i,j in SPLITS:
            for kind,W,r,idle,m,base,bound in [
                ('drop',*nums('1.365 .772467 .000402 3.300 .1501 .294706')),
                ('rise',*nums('.452 .000507 0 .04 .0101 .051468')),
                ('high',*nums('.38 .000001 .000402 .04 .0101 .029396')),
                ('delayed rise',*nums('.452 .000507 0 .04 .0101 .053636')),
                ('delayed high',*nums('.38 .000001 .000402 .0395 .008 .029507'))]:
                B = F('.20016' if 'delayed' in kind else '.10016')
                gap0,x0,y0 = test(B+W*i,F('.00016')+W*j,
                                  r*i+idle*(36-i)+F('.01')-m,r*j+idle*(36-j))
                if 'high' in kind:
                    assert max(base,F('.0045')-gap0)+x0-i*F('.277')/c < bound
                else:
                    assert base+max(x0,y0+gap0)-min(0,gap0) < bound
            for pick in range(2):
                if not (i,j)[pick]:
                    continue
                b = [F('.10016')+i*F('.176'),F('.00016')+j*F('.176')]
                d = [i*REV+F('.07'),j*REV]
                b[pick] += F('.842')
                d[pick] -= F('.52875')
                gap0,x0,_ = test(*b,*(t+TOP*F('.00265') for t in d))
                assert F('.0751')+min(gap0,0)>F('.055') and F('.185')/70<F('.00265')
                assert x0-F('.1099') < -F('.074212')
    assert [1-F('.294706'),1+F('.051468'),1-F('.029396'),1-F('.074212')] == list(nums('.705294 1.051468 .970604 .925788'))
    assert 1-F('.029507') == F('.970493') and 1-F('.297') == F('.703')
    assert 1+F('.053636') == F('1.053636') and F('.89')+F('39.3')/1000 == F('.9293')
    print("Guard, high flag, no-crossing and return comparisons pass for all 14 splits")


def low_grid():
    """Rational chord method, independent of the Lean integer rounding."""
    edges = nums('0 .25 .65 1 1.2 1.3 1.35 1.4 1.41 1.425 1.45 1.5 1.56 1.652')
    count, u, gain = 0, 2/G, F('81.25')
    assert edges[-1] == RM*TOP and gain*F('5.6')/140 == F('3.25')
    for m in range(5):
        b = F('.10016')+F('.166')*m+F('.103')*(4-m)
        remote = F('.00016')+F('.452')*(4-m)
        g = F('.509')*(I*m+F('.077'))
        assert g >= (m*I+(36-m)*IDLE+F('.06')+(4-m)*REV)*G/(1+G)
        H = F('.062028')-m*F('.201355')
        F0 = F('.062028')-max(m,1)*F('.201355')
        assert F0 < 0
        M = F('3.25')+F0
        def ceiling(c,r):
            return G*(max(F('.009')*c,r*g)+b+F('.1'))+remote
        for c,R in product((70,TOP),(0,RM)):
            Z = ceiling(c,c*R)+F0+gain*M/280
            assert b+(max(Z,0)+c*R*H)/u < F('.0393')*c
        for lo,hi in zip(edges,edges[1:]):
            c = max(70,50*lo)
            if lo:
                N = F('3.25')+H+max(F('.009')*TOP/lo,g)+(b+remote)/lo
            nodes = {lo,hi,min(hi,max(lo,u/48))}
            for t in range(56):
                x,total = F(0),ceiling(TOP,hi)-F(t,10)
                for remaining in range(24,0,-1):
                    age = F(remaining,24)
                    boost = min(F('3.25'),gain*(F(t+1,10)+M*age)/140)
                    if lo:
                        boost = min(boost,gain*age*N/c)
                    end = total+(boost+F0)/24
                    f = max(total,end,0)-u*x
                    x += max(max(0,f+r*(H+boost))/max(u,24*r+u/2) for r in nodes)
                    total = end
                assert x+b < F('.0393')*c, (m,lo,t)
                count += 1
    assert count == 5*13*56
    print("Low flag:",count,"boxes x 24 steps, plus tails")


def long_pole(p):
    """Recalculate the binding four-remote T2p chord from raw receipts.
    This redoes one limiting box. The saved minimum and full grid are from W.
    """
    left,right = nums('.03022 .03023')
    def rate(w):
        return 4*(p['load'][1]*(1+w)+F('.0034'))+68*p['idle_L_I'][1]*(1+w)+F('.01')
    i = p['idle_L_I'][1]*(1+right)
    ai = p['ready_H'][1]*p['idle_L_ds'][1]
    b = 72*ai+F('.1')
    r = 72*ai+4*span(p['qL'])
    offset = -F('.514')*(p['zL'][0]+F('.05'))-F('.166')*(p['zH'][0]+F('.05'))
    W = r+4*(F('.6604')+F('.034')+offset)
    assert 0 < offset < F('.218076')
    lo,hi = nums('1.3 1.4')
    def gap(u,v):
        return max(F('.63'),hi*(G*max(u,v)+min(u,v))/(1+G))
    send = F('3.31')
    D = gap(send,4*p['IL'][1]*(1+right)+32*i)
    E = gap(-4*p['IH'][0]*(1+right),36*i+F('.06'))
    load = rate(right)-F('.01')-36*i
    a = max(gap(send,load)+b,G*(E+r)+F('.00001'))
    take = 4*p['below850_IL'][1]*(1+right)+32*i
    small = gap(send,take)
    H = 70*(F('.2977')-F('.15'))
    elapsed = (H-r)/(take-small/hi)
    assert 0 < small < D and elapsed > 0
    forward = small+(D-small)*exp_upper(2*elapsed/(G*hi))+b+r
    reverse = E+b+r
    assert max(forward,reverse,a) < H
    bank = min(2*H-forward-a,2*H-reverse-a,H+G*(H-reverse-a))-W-b

    # Recreate outward graph heights. Check the two slopes directly as rationals.
    scale = 10**8
    def ceil(x):
        return F(math.ceil(x*scale),scale)
    def floor(x):
        return F(math.floor(x*scale),scale)
    credit,J,step = nums('.077 3.35 .005')
    assert 2*credit*J*(1+lo/F('1.3'))+credit**2*J**3 < lo/G
    alpha = ceil(F('3.25')/F('5.6'))
    raw = ceil(36*i+F('.01')-F('3.3'))
    for n in range(1800,0,-1):
        d = n*step
        paid = floor(credit*max(0,J-step)**2)
        cmd = ceil(alpha*max(0,min(d,max(d-paid,2*(d-floor(a)+1)))))
        alt = ceil(2*alpha*max(0,d-floor(a)))
        z = floor(a)-d
        wire = ceil(max(0,ceil(W)-min(z,floor(z/G)))/lo)
        if J <= max(cmd,alt)+F(2,scale):
            assert J == F('3.35')
            continue
        tests = [(cmd,max(0,raw+J+ceil(load))),(alt,max(0,raw+J+wire))]
        move = min([step]+[floor((J-c-F(1,scale))*step/(step+2*v)) for c,v in tests])
        assert 0 <= move <= step
        assert all(move*2*v < step*(J-move-c) for c,v in tests)
        J -= move
    assert J == F('1.68130577')
    def excess(w):
        mu = F('3.30')-rate(w)
        assert J > mu > 0
        def series(x):
            t = (x-1)/(x+1)
            return sum(2*t**n/n for n in range(1,18,2))
        x, log = J/mu, F(0)
        while x >= 2:
            x /= 2
            log += series(F(2))
        return 2*(J-mu*(1+log+series(x)))
    A,B = excess(left),excess(right)
    assert A < bank < B
    return left+(right-left)*(bank-A)/(B-A)


def limits(p,storage):
    saved = {r[0]:r for r in rows('margins.csv')}
    vals = {k:F(r[-1]) for k,r in saved.items()}
    assert len(vals) == 17 and storage == vals['S'] and dec(100*storage,6)=='0.026569'
    assert F('.05')*F('.9')==F('.045') and F(160,9) < 24
    for k,v in vals.items():
        assert saved[k][3] == 'open' and 0 < F(saved[k][2]) <= 100*v
        assert saved[k][5:8] == ['yes' if F(pct,100)<v else 'no' for pct in (5,10,20)]
    # Source and keeper roots include no widening of the exogenous inputs.
    idle = p['idle_L_I'][1]
    assert F('.005')*(F('.514')+F('.166')) == F('.0034')
    for tags,count,rows_total,cap in [
        ('L4 M5',4,64,'3.300'),('L8 M9',8,64,'6.213'),
        ('T1d T1p',4,72,'3.300'),('D4 D0 D1d D2p',4,64,'3.45'),('D8',8,64,'6.85')]:
        slope = count*p['load'][1]+(rows_total-count)*idle
        start = slope+count*F('.0034')+F('.01')
        if tags.startswith('L4'):
            assert (start,slope)==nums('3.123978948 3.100378948')
        for tag in tags.split():
            assert start+slope*vals[tag] == F(cap) and saved[tag][4]==f'{count}/source'
    assert (71*idle+p['IH'][1])*(1+vals['T0'])==F('.03')
    assert vals['T2p']==long_pole(p)
    assert F('.03') < vals['T2p'] < F('.05') < vals['T1d']
    assert storage < F('.01')
    for k in ['D4','D8','D0','D1d','D2p']:
        assert vals[k] > F('.1')
    print("Storage, source, keeper and long-pole limiting fractions agree")
    return vals


def converse(p,vals):
    recorded = {int(r.split()[0]):r.split() for r in (DATA/'charges.txt').read_text().splitlines()[1:10]}
    assert p['fast'][0] == F('.686815713') and F('.516')+F('.116')==F('.632')
    span_one = span(p['QL'])+F('.516')*span(p['zL'])+F('.116')*span(p['zH'])
    assert span_one == F('1.748399028944')
    assert p['idle_H_I'][0] == F('.000000035') and p['idle_H_dd'][1]==F('.862240186')
    assert p['ready_H'][1]==F('.055000001') and p['idle_L_ds'][1]==F('.000037665')
    ai = p['ready_H'][1]*p['idle_L_ds'][1]
    def cut(k,n,C,head):
        fade = k*p['fast'][0]+n*p['idle_H_I'][0]
        L = fade+k*F('.005')*F('.632')+head
        B = F('.40')*(C+n*p['idle_H_dd'][1])+k*span_one+2*n*ai
        if C==90:
            assert (L,B)==tuple(map(F,recorded[k][4:6]))
        return L,B,fade
    for k,n,C,cap,D,draw,excess,label in [
        (5,59,90,'3.3',434,'3.459880630','.140189','X5'),
        (9,55,90,'6.213',10450,'6.219783342','.004453','X9'),
        (4,28,45,'2.5',160,'2.759903832','.176311','X4far')]:
        L,B,fade = cut(k,n,C,F('.01') if C==90 else F(0))
        assert L == F(draw) and F('.40')/F('.160')==F('2.5')
        slack = (D-26)*(L-F(cap))-B
        assert F(excess)<slack<F(excess)+F('.000001')
        assert slack == (D-26)*fade*vals[label]
        assert (D-27)*(L-F(cap)) <= B
    L,B,fade = cut(5,59,90,F('.01'))
    assert L-F('3.3')==F('.159880630') and fade==F('3.434080630')
    for percent,D in [(0,434),(1,545),(3,1171)]:
        net = L-F('3.3')-fade*F(percent,100)
        assert D == 27 + B//net
        assert (D-27)*net <= B < (D-26)*net
        if percent==3:
            assert net==F('.0568582111') and B<F('65.092') and (D-26)*net-B>F('.01154')
    assert L-F('3.3')-fade*F('.05')<0
    L,B,_ = cut(4,60,90,F('.01'))
    assert L==F('2.769904952') and L-B/(80-26)>F('1.590')
    loss = p['launch_QH'][0]-p['plateau_QH'][1]
    assert loss==F('.176268158') and F(11,64)==F('.171875')
    assert loss-F(11,64)==F('.004393158') and 4*F('22.5')==90 and 4*16==64
    print("Three adverse cuts, whole-line deadlines 434 / 545 / 1171 ps and leaf deficit pass")


def ledger(name):
    return [line.split() for line in (DATA/name).read_text().splitlines()]


def ints(row):
    return tuple(map(int,row))


def inside(x,y):
    return len(x)==len(y)==24 and all(a<=b for a,b in zip(x,y))


def contact(row,tag,before,after,noise=5000,retain=True):
    assert row[0]==str(tag) and len(row)==54 and inside(after,before)
    n,lo,hi,l,h = ints(row[1:6])
    assert n>0 and -440<lo<=hi<1440 and -440<l<=h<1440
    if retain:
        assert lo>500>h
    for j in range(24):
        count,drift = ints(row[6+2*j:8+2*j])
        assert 0<=count<=n and (count==0)==(drift==-100000000)
        if count:
            assert after[j]-before[j]-noise-drift>=50, (tag,j)
    return lo,h


def writes():
    receipt = ledger('write.ledger')
    assert ints(receipt[0])[0]>0 and ints(receipt[0])[1:]==(-440,1440,10,100,30)
    outer,memory,*steps = map(ints,ledger('write.levels'))
    assert steps[0]==outer and len(steps)==31 and outer[::2]==outer[1::2]
    assert inside(memory,outer) and inside(steps[-1],memory)
    contact(receipt[1],"free",outer,outer,retain=False)
    stored = contact(receipt[2],"stored",memory,memory)
    for j in range(30):
        contact(receipt[j+3],j,steps[j],steps[j+1],retain=False)
    # Perturb only a used projection and test the logic independently of digests.
    bad = list(receipt[2])
    assert int(bad[6]) > 0
    bad[7] = '-5049'
    try:
        contact(bad,'stored',memory,memory)
    except AssertionError:
        pass
    else:
        raise AssertionError('accepted 49 nA on a required 50 nA contact')
    end = contact(receipt[33],"end",steps[-1],steps[-1])
    assert stored==(550,290) and end==(680,180)
    # Lower clock starts at the rail launch. The ledger bands are disjoint.
    key, start, stop = receipt[34]
    x, stop = int(start), int(stop)
    assert key == 'early' and x < stop
    elapsed = F(0)
    for tag, left, right, speed in receipt[35:]:
        a, b, v = map(int, (left, right, speed))
        assert tag == 'band' and a == x < b <= stop and v > 0
        elapsed += F(b-a, v)
        x = b
    assert x == stop and dec(elapsed,3) == '2.520'
    print('First write from opposite rails, joint crossing lower bound', dec(elapsed,3), 'ps')
    trap, = map(ints,ledger('trap.levels'))
    meta,adverse = ledger('trap.ledger')
    assert int(meta[0])>0 and ints(meta)[1:]==(-440,1440,10,320,0)
    assert contact(adverse,'trap',trap,trap,0)==(650,270)

    idle, = map(ints,ledger('idle.levels'))
    ports = ledger('port.ledger')
    assert int(ports[0][4])>0 and 90*10**6+64*int(ports[0][5])>0
    contact(ports[1],'idle',idle,idle)
    half = ledger('half.ledger')
    assert len(half)==16 and min(ints(half[0][1:]))>0
    z = ints(half[2])
    assert inside(idle,z)
    assert contact(half[3],"same",z,z)==(610,400)
    for j in range(6):
        to = ints(half[5+2*j])
        contact(half[4+2*j],j,z,to)
        z = to
    assert inside(z,memory)
    ret = ledger('restore.ledger')
    assert len(ret)==111 and ints(ret[0])==memory
    for j in range(55):
        contact(ret[2*j+1],j,ints(ret[2*j]),ints(ret[2*j+2]))
    assert inside(ints(ret[-1]),idle) and inside(idle,memory) and 6+55<=65

    devices = {row[0]:[F(x,10**6) for x in ints(row[1:])] for row in ports[2:]+[half[1]]}
    h,l = devices['idleH'],devices['idleL']
    c = 90+63*min(h[4],l[4])
    C = 110+63*max(h[5],l[5])
    a,b,d,e = ints(ports[1][2:6])
    cross = 63*max(h[6]*(b-a),l[6]*(e-d))/1000
    assert c==F('140.392377') and cross==F('.00734832')
    assert devices['free'][:2]==list(nums('-.034061 .980355'))
    def mag(r):
        return max(abs(r[2]),abs(r[3]))
    base = 63*max(mag(h),mag(l))+F('.01')
    for cap,gain,T,setup,later,first,repeat,recharge in [
        (F('3.3'),100,0,51,53,91,93,65),(F('2.3'),460,F('1.08'),78,82,118,122,114)]:
        assert setup+10+30==first and later+10+30==repeat
        delta,extra = cap/gain,2*cap*T
        assert extra==0 or extra==F('4.968')
        for mode in ('free','low','high','drain'):
            row = devices[mode]
            bill = span(row)+cross+F('.10')+extra
            rate = cap-base-mag(row)
            assert rate>0 and (F('.05')-delta)*c>bill
            if not T:
                assert F('.009')*c>bill
                if mode=='drain':
                    assert F('.008')*c>bill and 15*rate>F('.017')*C+bill
            if mode!='free':
                continue
            opposition = F('.01')+63*max(0,-h[2],-l[2])+max(0,-row[2])
            assert recharge*rate>C*(1-delta)+bill
            for t,initial in [(setup,F('1.003')),(later,F('1.05') if T else F('1.041'))]:
                assert (cap-opposition)*t>C*(initial-F('.05')-delta)+bill
            if T:
                assert (recharge-65)*rate>C*(F('.05')-delta)+bill
            else:
                assert delta==F('.033') and F('.041')-delta==F('.008')
                assert c*F('.008')-bill==F('.001374696')>F('.001374')
    print("Write, nonwrite, 6 + 55 recovery steps, both drivers and half-selection pass")
    return f"30 {end[0]} {end[1]} {stored[0]} {stored[1]} 610 400"


def baseline():
    # Check both sides of the change in packet count, not just endpoints.
    ref = {}
    for line in (DATA/'timing.txt').read_text().splitlines():
        key = ' '.join(line.split()[:3])
        ref[key] = F(line.split('(')[-1].split()[0])
    e = F('.00003')*F('.12')*63
    def lower(t,k):
        w = F('.1')*k+e
        low = F('.569')*(t-10)-F('.52')*(F('.531')+F('.05')*k)-F('.496')-w
        high = F('.000001')*t+63*(F('.000147')*t+F('.0007')*(F('.4')+F('.05')*k))-F('.248')+w
        assert min(low,high)>0
        return low/F('164.369')-high/F('140.778')-F('.006')
    for t,k in [(29,3),(30,4),(35,4)]:
        assert lower(t,k)==ref[f'refined {t}, {k}'] < lower(t+1,k)
    assert dec(min(lower(29,3),lower(30,4))*1000,3)=='50.322'
    assert dec(lower(35,4)*1000,3)=='69.205'
    rise = F('.00031')*F('9.99')+F('1.32')*F('.01')
    def upper(t):
        low = rise+F('.7158')*(t-10)+F('.47')*(F('1.56')-F('.005')*(t-10))
        low += 63*F('.000001')*t+e-F('.01')*t-F('.258')
        high = F('.366')+F('.000001')*t+e-F('.01')*t
        assert min(low,high)>0
        return (low+high)/F('160.4')-F('.006')
    assert (rise+64*F('.000001')*10+2*e+F('.442'))/F('160.4')-F('.006')<0
    assert upper(10)<upper(22)==ref['example through 22']
    assert 1000*upper(22)==F(16036717,320800)<F('49.990')
    print("Floating read and adverse fractions pass")


# Each group is an ordered numerical specification. The named routines above
# verify derived entries. Hypotheses are fixed by the pinned source anchors.
# Index, layout and algebra literals are included to catch omissions.
def expected(doc,vals,bands):
    def pct(name,n=6):
        return dec(vals[name]*100,n)
    def clearances():
        specs = [
            ('L4','4 5 3.300 50 24'), ('L8','8 6.213 50 24'), ('M9','9 6.213 51 25'),
            ('T0','3.300 80 40'),('T1d','1 3.300 80 40'),('T1p','1.08 3.300 80 40'),
            ('T2p','2 3.300 80 40'),('D4','4 3.45 50 24'),('D8','8 6.85 55 25'),
            ('D0','3.45 90 40'),('D2p','3.45 80 40')]
        raw = {r[0]:r[1] for r in rows("margins.csv")}
        for tag,line in specs:
            _,cap,sense,pre = ('x '+line).rsplit(' ',3)
            assert cap+' mA' in raw[tag] and sense+'/'+pre+' ps' in raw[tag]
        assert vals['L4']==vals['M5'] and vals['D1d']==vals['D2p']
        return ' '.join(line+' '+pct(k) for k,line in specs)
    # Read the exact theorem tokens, including strict signs in the anchor file.
    def anchor(name,phrase):
        assert phrase in doc["sources"][name]["anchors"]
        return re.findall(r'\d+(?:\.\d+)?',phrase)
    thm = 'H/delay/Certificate.lean'
    v = anchor(thm,'Ioo 0.703 1.053636')+anchor(thm,'0.970493 < p.h.v t')+anchor(thm,'p.h.v t < 0.9293')
    delayed = ' '.join(dec(F(x),6) for x in v)
    instant = ' '.join(dec(1+sign*F(anchor('H/resistive/PROOF.md',lit)[0]),6)
                      for sign,lit in [(-1,'0.294706'),(1,'0.051468'),(-1,'0.029396'),(-1,'−0.074212')])
    hold = anchor('H/check.sh','row 1000 30 1.254')[-1]
    return {
        'opening':'21 24',
        'theorem':'0.70 1.10 3.300 20 80 40 0.950',
        'results':f'2 2 {instant} 4.175 1 {delayed} 4.179 2 0.700 1.100 0.970 0.930 4.5',
        'decisions':'41.193 20.493 0.97 0.493 20 434 80',
        'decision':'2 3 5 1 1',
        'hardware':'1 27 1 45 0.2 30 10 12',
        'load':'0 0.020 1 36 70 0.7977 0.8623 1.035 82.6 32 45 55 50 77.5936 1.035 75.5264 0.28 0.29 50 0.576224',
        'clock':'0 1 0.98 1 10 80 4 0 0 10 10 84 80 84 84 88 88 128',
        'law':'3.300 0.05 0.05 5 1 0 0.05 0.05 0.89 0.04 0 0 0 1 0 0 2 0 0.05',
        'envelope':'0.85 0.04 0.99 0.06 0.89 0.04 1.01',
        'restore':'1 0 40 40 40 11.904 0.7024',
        'scale':'2 79.6 80 264',
        'inputs':'0.25 3 1 4.5 10 0.05 0.10 0 10 0 10',
        'faces':'0.005 0 32 17 16 0.35',
        'loadflow':'1 0.514 0.166 0.769066387 0.85 0.522 0.531360803 0.514 0.166 0.6604 0.660347221 0 0.772467 0.514 0.166 0.52875 0.842 0.005 0.514 0.166 0.005 0.522 0.522 1.191350479 0.370557001 0.05',
        'hold':f'0 1 1 30 {hold} 10',
        'balance':'0 1 0 0 1 1 0.820 1.035 0.00016 0.452 0.10',
        'gap':'0 1 1 1 0.009 1 1.335178 0.000402 36 3.31 0.000507 0 1 0.000507 1 0 0.06',
        'comp':'1 1 0.514 0.166 0.218076 0 0.00016 1.365 0.10 0.15 0 1 3.127204',
        'debt':'0 0.15 1 0.15 1 0 1 0 0.0350 0.0552 0.15 70 0 1 0 0.85 140 0 0 1 0 2 3.65925 0.703 0.0885 3.178 0.757486 0.823680 0.0815 5.430 1.407612 2.251680 81.25 140 3.300 3.127204 1 2 2',
        'bank':'0.1143 0.0363 70 0.147 0.1143 0.147 0.0885 5.56032 0.823680 0.147 0.147 0.0363 0.0885 0.1009 0.0825',
        'pair':'0 0 1 0 0 1 2 0 1 0 1 0 0 1 2 0 1 0 0 1 2',
        'shift':'0 0.05 0.10 4.82097 3.312028 0.277 1',
        'low':'0 0 0 0 0.89 1 1 1 0.89 11 12 30.795096 0.9293 30.6458072 0 0.062028 0.201355 0 2 11 5 13 56 24 0.89 39.3',
        'chord':'2 0 2 0 2',
        'handoff':'0.10058 0.00058 0.028 0.022 0.0217124 0.0015 0.060 0 0.297 0.055 0 0 1 0.002185 0.297 0.16 0 0.0015 1 0 18 18 82.6 0.16 1 18 18 22 4.5 39 4.179 40',
        'filterreturn':'0.2977 0.065',
        'widen':'0',
        'margins':clearances(),
        'marginrules':'100 32 32 50 55 1 2 64 90 110 3 40 0.97 0.93',
        'source':'3.123978948 3.100378948 3.300',
        'pole':'70 0 0 0.03022 0.03023',
        'storagecost':f"0.005 {pct('S')} 10 0.045 10 9 0.9",
        'cut':'',
        'adverse':'32 32 45 30 30 1 10 0.005 16 0.516 0.116 0.686815713 26 26 0.686815713 0.005 0.632 0.000000035 0.40 0.862240186 1.748399028944 2 0.055000001 0.000037665',
        'cases':f"5 59 0.010 3.300 3.459880630 434 0.140189 {pct('X5')} 9 55 0.010 6.213 6.219783342 10450 0.004453 {pct('X9',9)} 4 28 0 2.500 2.759903832 160 0.176311 {pct('X4far')} 90 160",
        'deadline':'0.159880630 3.434080630 0 27 1 545 3 1171 5',
        'necessary':'1.590 80 2.769904952 0.40 2.759903832',
        'cutexample':'3 0.0568582111 65.092 1170 0.01154',
        'write':'2 0 1.10 0 100 950 1050 30 0.98 1 0 1 3 16',
        'bands':bands,
        'writeproof':'24 30 50 0.5 0.5 2.520',
        'drivers':'64 90 110 3 1 0.10 10 50 1 1 100 3.300 51 53 91 93 65 1.08 460 2.300 78 82 118 122 114 10',
        'reuse':'2 4.968 0.001374 55 65 114',
        'writecost':'33 8 41 0.008 140.392377 0.980355 0.034061 0.00734832 0.10 0.001374696',
        'trap':'320 1 0.98 650 270 30 30 10 4 2',
        'baseline':'3 64 90 110 40 25 40 50.322 29 40 69.205 35 40 29 30 7 10 22 16036717 320800 49.990',
        'scope':'',
        'limits':'16 22.5 64 110 64 0.176268158 1.10 0.171875 0.004393158',
        'validation':'32 32 20 84 88 128 2 10 0.10',
        'credits':'3'
    }


# Also track written numbers, including ordinary prose and compounds.
COUNT_WORDS = {
    'opening':'one', 'theorem':'two one four two one two', 'results':'two',
    'decisions':'two one five five', 'decision':'four', 'hardware':'six one two',
    'load':'two one', 'clock':'zero one', 'inputs':'zero zero',
    'faces':'zero one one one', 'loadflow':'two', 'hold':'half',
    'balance':'zero one two', 'comp':'four', 'debt':'two four two', 'bank':'four',
    'shift':'one', 'low':'one zero zero one one', 'chord':'one',
    'margins':'two two two two two two', 'marginrules':'two one four four two',
    'source':'four', 'pole':'four', 'storagecost':'third',
    'adverse':'one half zero two', 'cases':'four', 'deadline':'five four',
    'necessary':'four', 'cutexample':'five one four five', 'write':'one one',
    'bands':'half', 'writeproof':'one', 'drivers':'one', 'reuse':'one half six', 'trap':'one',
    'baseline':'three four', 'scope':'one', 'limits':'four four one',
    'validation':'four five five one four one'
}
COUNT = re.compile(r'\b(?:zero|one|two|three|four|five|six|seven|eight|nine|ten|'
                   r'eleven|twelve|third|half|thirty|sixty|sixteen|twenty|hundred|thousand)\b')


def inventory(tex,spec):
    body = tex.split(r'\begin{document}')[1]
    pre,*sections = body.split('% @')
    assert not re.search(r'\d',pre) and len(sections)==len(spec)
    total = decimals = 0
    for group,(label,required) in zip(sections,spec.items()):
        name,_,s = group.partition('\n')
        assert name==label, (name,label)
        s = re.sub(r'\\(?:href|hrf|wrf)\{[^}]*\}', '',s)
        words = COUNT.findall(s.lower())
        assert words == COUNT_WORDS.get(label,'').split(), (label,words)
        got = re.findall(r'\d+(?:\.\d+)?',s)
        assert got == required.split(), (label,got,required)
        total += len(got)
        decimals += sum('.' in v for v in got)
    return total,decimals


def paper(doc,spec):
    tex = (ROOT/'paper.tex').read_text()
    probe = doc['sources']['H/resistive/src/probe.cpp']['anchors']
    assert 'inside(keep,-227025000,660347221)' in probe and 'p.id.hi>down(.769066387)' in probe
    assert all(v in tex for v in doc['commits'].values())
    total,decimals = inventory(tex,spec)
    assert digest(tex.encode())==TEXT_PIN, 'text/signs/links differ from the reviewed edition'
    tests = [('0.929300','0.929299'),('0.010005','0.010006'),('3.022030','3.022031'),
             ('1171','1170'),('680&180','681&180'),('0.001374696','0.001374697')]
    for a,b in tests:
        assert a in tex
        try:
            inventory(tex.replace(a,b,1),spec)
        except AssertionError:
            continue
        raise AssertionError('mutated number accepted '+a)
    # A sign-only mutation must fail the edition check even with unchanged digits.
    flipped = tex.replace('-0.005$ mA','+0.005$ mA',1)
    assert inventory(flipped,spec)==(total,decimals) and digest(flipped.encode())!=TEXT_PIN
    changed = tex.replace('one to four available rows','one to five available rows',1)
    try:
        inventory(changed,spec)
    except AssertionError:
        pass
    else:
        raise AssertionError('accepted a higher row count in prose')
    print(f"{len(spec)} text blocks, {total} numerical tokens including {decimals} decimals")
    print("Rejected six number changes, a count in prose, a sign and a damaged write projection")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--sources',nargs=2,type=Path,metavar=('READ','WRITE'))
    ap.add_argument('--inventory',action='store_true',help="also print the audited numbers by section")
    ap.add_argument('--pdf', action='store_true', help='verify the supplied PDF edition by digest')
    args = ap.parse_args()
    if args.pdf:
        assert digest((ROOT/'paper.pdf').read_bytes()) == PDF_PIN, 'PDF differs from supplied edition'
        print('PDF matches the inspected edition')
    doc = sources(args.sources)
    protocol()
    p,s = inputs()
    guards()
    low_grid()
    vals = limits(p,s)
    converse(p,vals)
    bands = writes()
    baseline()
    spec = expected(doc,vals,bands)
    paper(doc,spec)
    if args.inventory:
        for k,v in spec.items():
            print(k,v)
    print('PASS numerical checks only. Device bounds and continuous proofs assumed.')


if __name__ == '__main__':
    main()

