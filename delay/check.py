"""Two taps, one fixed delay in [0,1] ps. Run with python3 -B check.py.
All tests use exact fractions. Decimals in the output are for display only.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O")


def nums(s):
    return tuple(map(F, s.split()))


g, C, Rm, J, I, rev = nums("1.035 82.6 .020 .000402 1.335178 .000507")
splits = [k for k in product(range(5), repeat=2) if 1 <= sum(k) <= 4]
assert len(splits) == 14 and sum(bool(n) for k in splits for n in k) == 20
corners = list(product([70, C], [0, Rm]))


def show(title, values, limits):
    assert all(x < b for x, b in zip(values, nums(limits), strict=True))
    print(title, *(f"{float(x):.12f}" for x in values))


def pair(c, R, b, d):
    assert min(b) > 0 > sum(d)
    level = g*sum(b)/2
    w = (R*(d[1]-d[0])+(b[0]-b[1])/c)/2
    for i in (0, 1):
        assert (2*i-1)*w+level/(g*c)-b[1-i]/c-d[i]*R == -sum(d)*R/2
    return w, (level+b[0])/c, (level+b[1])/c


def comparisons(lag):
    # For lag=True the fourth entry covers only the no-recent-crossing case.
    results = [[] for _ in range(5)]
    rows = ["1.365 .772467 .000402 3.300 .1501", ".452 .000507 0 .04 .0101",
            ".380 .000001 .000402 .0395 .008" if lag else ".380 .000001 .000402 .04 .0101",
            ".176 .000507 0 -.06 -.1099"]
    start = F(".297" if lag else ".295")
    v = start/sum(F("6.4")**i/factorial(i) for i in range(25))
    assert v < F(".000493483" if lag else ".000490160")
    for c, R in corners:
        w, a, z = pair(c, R, nums(".10058 .00058"), nums("-.028 .022"))
        assert 0 < w and max(a, z+w) < F(".002185")
        assert C*F(".16")*(1+18*R) < 18 < 40-C*F(".16")
        results[4].append(F(".0015")+max(v+a, (1+18*R)*v+w+z))
        for k in splits:
            for t, row in enumerate(rows):
                if lag and t == 0:
                    continue
                W, r, j, m, base = nums(row)
                for pick in ((0, 1) if t == 3 else (None,)):
                    b = [F(".00016")+W*n for n in k]
                    d = [r*n+j*(36-n) for n in k]
                    b[0] += F(".2" if lag and t in (1, 2) else ".1")
                    d[0] += F(".01")-m
                    if t == 3:
                        if not k[pick]:
                            continue
                        b[pick] += F(".842")
                        d[pick] -= F(".52875")
                        speed = F(".00265")
                        first = F(".071" if lag else ".0751")
                        if lag:
                            base = F("-.108")
                        assert (first-base)/(68 if lag else 70) < speed
                        d = [x+C*speed for x in d]
                    w, a, z = pair(c, R, b, d)
                    if t < 2:
                        ans = base+max(a+max(0, -w), z+max(0, w))
                    elif t == 2:
                        ans = max(base, F(".0045")-w)+a-F(".277")*k[0]/c
                    else:
                        assert first+min(0, w) > F(".054" if lag else ".055")
                        ans = base+a
                    results[t].append(ans)
    assert len(results[3]) == 80
    return [max(r) for r in results if r]


def guard():
    v39 = F(".297")/sum(F("6.24")**i/factorial(i) for i in range(25))
    assert F(".0015")+F(".002185")+F("1.36")*v39 < F(".0045")
    assert 32*J+4*F(".0022121")+40*F(".000005") < F(".022")
    assert F(".297")+F(".002185") < F(".30")
    assert F(".079314")+F(".372494") <= F(".452")
    assert F(".372494")-F(".206625") <= F(".166")
    assert F(".300")-F(".197") == F(".103")
    assert F(".769066387")+F(".005")*F(".68") <= F(".772467")
    assert F(".531360803")-F(".005")*F(".522") >= F(".52875")
    assert F(".522")*sum(nums("1.191350479 .370557001 .05")) <= F(".842")
    assert F(".514")*F(".320557001")+F(".166")*F(".186395987") < F(".218076")
    assert sum(nums(".452 .6604 .034 .218076")) < F("1.365")
    L = 4*F(".772467")+68*J+F(".01")
    assert L == F("3.127204") and 4*I+68*J+F(".06") < F("5.43")
    assert L+F(".05") < F("3.178")
    assert 70*(F(".15")-F(".0045")) > F("5.43")
    assert 70*(F(".12")-g*(sum(nums(".087 .0551 .0273"))-F(".12"))) > F("3.312028")
    for k0, k1 in splits:
        b0, b1 = F(".10016")+k0*F(".452"), F(".00016")+k1*F(".452")
        i0, i1 = [I*k+(36-k)*J for k in (k0, k1)]
        def gap(a, b):
            return max(F(".009"), Rm*(g*max(a, b)+min(a, b))/(g+1))
        d1 = gap(F("3.31")+rev*k0, i1)
        d0 = gap(rev*k1, i0+F(".06"))
        assert d1 < F(".087") and d0 < F(".0551") and (b0+b1)/70 < F(".0273")
        A, B, D1, D0, M = nums(".0885 .035 .1143 .0363 3.178" if k1 == 4
                                else ".0815 .0552 .1009 .0825 5.43")
        assert d1+b0/70 <= A and d0+b1/70 <= B
        assert d1+(b0+b1)/70 <= D1 and d0+(b0+b1)/70 <= D0
        assert A > g*B and (k1 < 4 or 70*(A-g*B) > M)
        assert M/140 < F(".04")
        slope = F("81.25")*M/140
        debt = (slope+L-F("3.30"))**2/(2*slope)
        def lower(x):
            return min(x, g*x)
        x = F(".297")-F(".15")
        bank = 70*min(lower(x-D1)+lower(x-A), x+lower(x-D0-A))-F("5.56032")
        assert 0 < debt < bank and slope+L > F("3.30")
        if (k0, k1) in [(0, 4), (1, 3)]:
            print("drop", (k0, k1), "debt, bank (fC)", float(debt), float(bank))


def excursion():
    # Enclose the entire charge comparison, including the interiors of the
    # time intervals. No circuit trajectory or discrete delay is used.
    edges = nums("0 .25 .65 1 1.2 1.3 1.35 1.4 1.41 1.425 1.45 1.5 1.56 1.652")
    assert edges[-1] == C*Rm
    steps, u, gain = 24, 2/g, F("81.25")
    for m in range(5):
        b = F(".10016")+F(".166")*m+F(".103")*(4-m)
        r = F(".00016")+F(".452")*(4-m)
        G = F(".509")*(I*m+F(".077"))
        assert (m*I+(36-m)*J+F(".06")+(4-m)*rev)*g/(1+g) <= G
        h = F(".062028")-m*F(".201355")
        f = F(".062028")-max(1, m)*F(".201355")
        assert f < 0 and gain*F(".04") == F("3.25") and gain/140 < 1
        M = f+F("3.25")
        early, late = 0, 0
        def ceiling(c, rho):
            # At Q=0 the head interval between both auxiliary voltages
            # contains twice the line history.
            return g*(max(F(".009")*c, rho*G)+b+F(".10"))+r
        for c, R in corners:
            tail = ceiling(c, c*R)+f+gain*M/280
            late = max(late, (b+(max(0, tail)+h*c*R)/u)/c)
        for lo, hi in zip(edges, edges[1:]):
            c = max(70, 50*lo)
            K = ceiling(C, hi)
            if lo:
                N = F("3.25")+h+max(F(".009")*C/lo, G)+(b+r)/lo
            points = {lo, hi, min(hi, max(lo, u/(2*steps)))}
            for i in range(56):  # d >= 5.6 is covered by the last bin (use c=70 in P)
                S, X = K-F(i, 10), F(0)
                for j in range(steps):
                    t = 1-F(j, steps)
                    p = min(F("3.25"), gain*(F(i+1, 10)+M*t)/140)
                    if lo:
                        p = min(p, gain*N*t/c)
                    T = S+(p+f)/steps
                    z = max(0, S, T)-u*X
                    X += max(0, max((z+a*(p+h))/max(u, steps*a+u/2) for a in points))
                    S = T
                early = max(early, (X+b)/c)
        show(f"head L count {m}, rise over .89 V, first ps / later", [early, late], ".0393 .0393")


show("zero delay", comparisons(False), ".294706 .051468 .029396 -.074212 .004175")
guard()
show("lag: rise, H, L without recent crossing, return", comparisons(True),
     ".053636 .029507 -.072312 .004179")
excursion()
print("PASS")
