"""Outward-rounding checks and independent exact arithmetic in physical units."""
import csv
from fractions import Fraction as F
from itertools import product
from math import factorial

# One copy of each device constant. The checks below use these values and
# constants() asks the Lean kernel whether the Lean files use the same ones.
# Rows of TESTS: W, r, j, m, least reference (drop, rise, only H, some L).
TESTS = [tuple(map(F,row)) for row in [
    ('1.365','.772467','.000402','3.300','.1501'),
    ('.452','.000507','0','.04','.0101'),
    ('.380','.000001','.000402','.04','.0101'),
    ('.176','.000507','0','-.06','-.1099')]]
LIMITS = [F(v) for v in ['.294706','.051468','.029396','-.074212','.004175']]
IDLE, HEAD, NOISE = F('.00016'), F('.10'), F('.01')
SIGNAL_W, SIGNAL_R, SPEED = F('.842'), F('.52875'), F('.00265')
SAVED, OPEN, LAUNCH = F('.277'), F('.0045'), F('.185')
CMIN, CMAX, RATIO, RMAX = F(70), F('82.6'), F('1.035'), F('.020')
BACK = [F(v) for v in ['.10058','.00058','-.028','.022']]
START, RATE, REST, LEFT = F('.295'), F('.16'), F('.0015'), F('.000490160')
GUARD, SPLIT = F('.40'), [k for k in product(range(5),repeat=2) if 1 <= sum(k) <= 4]
# k, idle rows, shunt, bias, supply, deadline, rate, reserve, excess
EXITS = [(5,59,90,F('.01'),F('3.3'),434,F('3.459880630'),F('65.092'),F('.140')),
         (4,28,45,F(0),F('2.5'),160,F('2.759903832'),F('34.651'),F('.176'))]
REMOTE = F('.160')
LEAK, LEAF = F('.000000531'), F(110,64)


def check(base):
    from exact import parse, check as charge_check
    ref = base/'capacity/evidence'
    raw = (ref/'ports.csv').read_bytes()
    p = parse(raw)
    assert charge_check(p)[0] == (ref/'charges.txt').read_text()
    for name, unit, lo, hi in list(csv.reader(raw.decode().splitlines()))[1:]:
        if name == 'launch_QH':
            assert unit == 'fC'
            p[name] = (F(int(lo),10**9), F(int(hi),10**9))

    def span(key):
        return p[key][1]-p[key][0]

    def mag(key):
        return max(map(abs, p[key]))

    def worst(fmt):
        return max(mag(fmt.replace('*', s)) for s in 'HL')

    for key, pair in [('load',(514,166)), ('signal',(522,0)), ('fast',(516,116))]:
        for suffix, q in zip('ab', pair):
            a,b = p[key+'_'+suffix]
            assert q-1 < a <= q <= b < q+1
    assert p['load'][1] == F('.769066387')
    assert p['load'][1]+F('.005')*F('.680') <= TESTS[0][1]
    assert p['signal'][0]-F('.005')*F('.522') >= SIGNAL_R
    assert p['IH'][1] <= TESTS[2][1] and p['IH'][0] >= -TESTS[1][1] == -TESTS[3][1]
    assert p['IL'][0] >= 0
    # These few additional interval premises are verified by probe.cpp in
    # device mode. They concern Q-.820 b, before taking the interval hull.
    assert F('.080')+F('.300') <= TESTS[2][0]
    assert F('.080')+F('.197') == SAVED
    assert F('.079314')+F('.372494') <= TESTS[1][0]
    assert max(F('.300')-F('.197'), F('.372494')-F('.206625')) < TESTS[3][0]
    clip = F('.6604')
    assert F('.660347221') < clip
    lo = min(F('-.590570'), F('-.372494')+clip)
    assert F('.079314')+clip-lo+F('.05')*F('.680') < TESTS[0][0]
    assert F('.522')*(span('zL')+F('.05')) <= SIGNAL_W
    for side in 'HL':
        for state in ['selected_', 'recovery_', 'ready_']:
            assert mag(state+side) < F('.35')
        for state in ['idle_', 'rec_']:
            a,b = p[state+side+'_dd']
            assert F('.7977') <= a <= b <= F('.8623')
    assert F('.7977') < F('.820') < F('.8623')
    ai = worst('ready_*')*worst('idle_*_ds')
    ar = worst('recovery_*')*worst('rec_*_ds')
    idle, rec = worst('idle_*_I'), worst('rec_*_I')
    assert min(p['idle_'+s+'_I'][0] for s in 'HL') >= 0 and idle <= TESTS[0][2] == TESTS[2][2]
    assert TESTS[1][2] == TESTS[3][2] == 0
    assert 72*ai <= IDLE
    for k in range(5):
        assert 2*((36-k)*ai+k*ar) <= BACK[1] == BACK[0]-HEAD
        assert (36-k)*idle+k*rec+40*F('.000005') < BACK[3]
    for n,C in [(32,45),(32,55),(36,50)]:
        c = C+n*F('.7977')
        assert CMIN <= c and C+n*F('.8623') <= min(CMAX,RATIO*c)
    assert F('55')+32*F('.8623') > RATIO*(45+32*F('.7977'))

    # Both sustained exclusions, including the preceding integer deadline.
    i = min(p['idle_'+s+'_I'][0] for s in 'HL')
    cap = worst('idle_*_dd')
    assert i == F('.000000035') and cap == F('.862240186')
    assert ai == F('.055000001')*F('.000037665')
    assert p['fast'][0] == F('.686815713')
    lost = span('QL')+F('.516')*span('zL')+F('.116')*span('zH')
    fast = p['fast'][0]+F('.005')*F('.632')
    for k,n,C,bias,supply,D,rate,reserve,excess in EXITS:
        L = k*fast+n*i+bias
        bank = GUARD*(C+n*cap)+k*lost+2*n*ai
        assert L == rate and bank < reserve
        assert (D-26)*(L-supply)-bank > excess
        assert (D-27)*(L-supply) <= bank
    assert GUARD/REMOTE == EXITS[1][4]
    assert F('.14493') < GUARD/L < F('.14494')
    q0, q1 = p['launch_QH'][0], p['plateau_QH'][1]
    gap = q0-q1-LEAF*F('.1')
    assert p['IH'][1] == LEAK
    assert gap == F('.004393158') and (GUARD/F('.010')+LEAK)*F('.0001') < gap
    sweep()
    return dict(i=i,cap=cap,ai=ai,lost=lost,fast=fast,q0=q0,q1=q1,gap=gap)


def pair(c,R,b,d):
    assert sum(d) < 0 < min(b)
    level = RATIO*sum(b)/2
    w = (R*(d[1]-d[0])+(b[0]-b[1])/c)/2
    for i, sign in enumerate([-1,1]):
        assert sign*w+level/(RATIO*c)-b[1-i]/c-d[i]*R == -sum(d)*R/2
    return w, (level+b[0])/c, (level+b[1])/c


def inputs(k,test,chosen=None,debt=0):
    """The widths and rates of one comparison, before any division."""
    W,r,j,m,_ = TESTS[test]
    b = [IDLE+W*n for n in k]
    d = [r*n+j*(36-n) for n in k]
    b[0] += HEAD+debt
    d[0] += NOISE-m
    if test == 3:
        assert k[chosen] > 0
        b[chosen] += SIGNAL_W
        d[chosen] -= SIGNAL_R
        d = [v+CMAX*SPEED for v in d]
    return b,d


def evaluate(c,R,k,test,chosen=None,debt=0):
    T = TESTS[test][4]
    w,a,z = pair(c,R,*inputs(k,test,chosen,debt))
    if test == 3:
        assert F('.055') < T+LAUNCH+w < F('.100') and LAUNCH/70 < SPEED
        return T+a
    if test == 2:
        return max(T,OPEN-w)+a-SAVED*k[0]/c
    return T+max(a+max(-w,0),z+max(w,0))


def sweep():
    values = [[] for _ in range(5)]
    v = START/sum((40*RATE)**j/factorial(j) for j in range(25))
    assert v < LEFT
    assert len(SPLIT) == 14
    for c,R in product([CMIN,CMAX],[F(0),RMAX]):
        for k in SPLIT:
            for j in range(3):
                values[j].append(evaluate(c,R,k,j))
            for i in range(2):
                if k[i]:
                    values[3].append(evaluate(c,R,k,3,i))
        w,a,z = pair(c,R,BACK[:2],BACK[2:])
        assert w > 0 and max(a,z+w) < F('.005')
        assert CMAX*RATE*(1+18*R) < 18 < 40-CMAX*RATE
        values[4].append(REST+max(a+v,w+z+(1+18*R)*v))
    assert len(values[3]) == 80
    for data, ceiling in zip(values, LIMITS):
        assert ceiling-F('.000001') < max(data) < ceiling
    for delay,target in [('.11','.299918330'),('.12','.300392194')]:
        d = evaluate(CMIN,RMAX,(0,4),0,debt=F('3.26')*F(delay))
        assert F(target) <= d < F(target)+F('1e-9')


def constants(q):
    """Lean statements with the values checked above. Lean must accept them all."""
    def real(v,n=0):
        # n keeps the trailing zeros with which Lean writes the number.
        while (F(v)*10**n).denominator != 1:
            n += 1
        text = f'{abs(F(v)*10**n).numerator:0{n+1}d}'
        text = text[:-n]+'.'+text[-n:] if n else text
        return f'(-{text} : ℝ)' if v < 0 else f'({text} : ℝ)'
    def units(v,scale=10**6):
        assert (F(v)*scale).denominator == 1
        return f'({F(v)*scale})'
    def table(rows):
        return '['+', '.join('('+', '.join(map(units,b+d))+')' for b,d in rows)+']'
    def show(p):
        return f'(fun p : Pair => (p.b₀, p.b₁, p.d₀, p.d₁)) ({p})'
    x = {name: real(value,dict(V=2,R=3,remote=3,noise=3,left=9).get(name,0))
         for name,value in dict(q,V=GUARD,C=CMIN,CM=CMAX,U=RATIO,R=RMAX,
         drop=TESTS[0][4],high=TESTS[2][4],low=-TESTS[3][4],first=TESTS[3][4]+LAUNCH,
         move=LAUNCH,speed=SPEED,both=CMAX*SPEED,saved=SAVED,open=OPEN,start=START,rate=RATE,
         rest=REST,left=LEFT,leak=LEAK,leaf=LEAF,remote=REMOTE,back=BACK[2],back1=BACK[3],
         noise=NOISE,**{f'z{i}':v for i,v in enumerate(LIMITS)}).items()}
    splits = '['+', '.join(f'({a}, {b})' for a,b in SPLIT)+']'
    out = []
    for i,name in enumerate(['dropTest','riseTest','highTest']):
        out.append(f"example : ({splits} : List (ℕ × ℕ)).map (fun k => {show(name+' k.1 k.2')}) =\n"
                   f"    {table(inputs(k,i) for k in SPLIT)} := by decide +kernel")
    picks = [(k,i) for k in SPLIT for i in range(2) if k[i]]
    out.append('example : (['+', '.join(f"({k[0]}, {k[1]}, {'true' if i else 'false'})" for k,i in picks)+
               f"] : List (ℕ × ℕ × Bool)).map (fun k => {show('lowTest k.1 k.2.1 k.2.2')}) =\n"
               f"    {table(inputs(k,3,i) for k,i in picks)} := by decide +kernel")
    out.append(f"example : {show('restore')} = ({', '.join(map(units,BACK))}) := by decide +kernel")
    g = {name: units(v,10**9) for name,v in dict(z2=LIMITS[2],high=TESTS[2][4],open=OPEN,
         first=TESTS[3][4]+LAUNCH,z3=LIMITS[3],low=TESTS[3][4],start=START,z4=LIMITS[4],
         rest=REST,left=LEFT).items()}
    nano = [units(v,10**9) for v in (TESTS[0][4],LIMITS[0],TESTS[1][4],LIMITS[1])]
    out.append(f"""example (k m : ℕ) (r : Bool) : checks k m r =
    [(dropTest k m, guardGaps (dropTest k m) {nano[0]} {nano[1]}),
     (riseTest k m, guardGaps (riseTest k m) {nano[2]} {nano[3]}),
     (highTest k m, highGaps (highTest k m) k),
     (lowTest k m r, lowGaps (lowTest k m r)), (restore,recoveryGaps)] := rfl
example (p : Pair) (k : ℕ) : highGaps p k =
    [nv {g['z2']} - p.err false + ⟨0,100000*{units(SAVED)}*k,0⟩ - nv {g['high']},
     nv {g['z2']} - p.err false + ⟨0,100000*{units(SAVED)}*k,0⟩ - nv {g['open']} + p.w] := rfl
example (p : Pair) : lowGaps p =
    [nv {g['first']} + p.w - nv 55000000, nv 100000000 - nv {g['first']} - p.w,
     nv {g['z3']} - nv {g['low']} - p.err false] := rfl
example : recoveryGaps.map (fun f => (f.a, f.x, f.z)) =
    [nv 300000000 - nv {g['start']} - restore.err false,
     nv 300000000 - nv {g['start']} - restore.w - restore.err true,
     nv {g['z4']} - nv {g['rest']} - nv {g['left']} - restore.err false,
     nv {g['z4']} - nv {g['rest']} - ⟨(nv {g['left']}).a,0,7000*{g['left']}*18/50⟩ -
       restore.w - restore.err true].map (fun f => (f.a, f.x, f.z)) := by decide +kernel""")
    five, four = EXITS
    def balance(line,nodes,e,supply):
        return (f"Balance {line} {nodes} (D-26) {x['V']} (fast {e[0]} {e[1]} {real(e[3])}) "
                f"{real(supply,3 if supply else 0)} (cap {e[1]} {e[2]}) (cost {e[0]} {e[1]})")
    out.append("""example (p : Pair) : p.level = {U}*(p.B false+p.B true)/2 := rfl
example (p : Pair) (c R : ℝ) (ok : p.good) (hc : {C} ≤ c) (hr : 0 < R) (H s : ℝ → ℝ)
    (h : Continuous H) (hs : Continuous s) : (build ok hc hr h hs).l = (fun _ => c) ∧
    (build ok hc hr h hs).u = (fun _ => {U}*c) := ⟨rfl,rfl⟩
example (c R E : ℝ) (hc : {C} ≤ c) (hr : R ∈ Ioc (0 : ℝ) {R}) (k m : ℕ) (n : k+m ≤ 4)
    (s : 0 < k+m) : ∃ ok : (dropTest k m).good, ∀ z : (build ok hc hr.1
      (continuous_const (y := {drop} + max (-(dropTest k m).offset c R) 0))
      (continuous_const (y := (0 : ℝ)))).Path E,
      ∀ t ∈ Icc 0 E, ∀ i, z.x i t < {z0} := drop hc hr k m n s
example (c R : ℝ) (k : ℕ) (p : Pair) (h : ∀ f ∈ highGaps p k, 0 < f.value c R) :
    max {high} ({open}-p.offset c R) + (p.level+p.B false-{saved}*k)/c < {z2} := highBound h
example (c R : ℝ) (p : Pair) (h : ∀ f ∈ lowGaps p, 0 < f.value c R) :
    0.055 < {first} + p.offset c R ∧ {first} + p.offset c R < 0.100 ∧
    -{low} + (p.level+p.B false)/c < {z3} := by simpa only [neg_mul] using lowBound h
example (c R t : ℝ) (hc : {C} ≤ c) (hr : R ∈ Ioc (0 : ℝ) {R}) (ht : 40 ≤ t) :
    let v := {start} * Real.exp (-{rate}*t)
    let a := (restore.level + restore.B false)/c
    let b := restore.offset c R + (restore.level + restore.B true)/c
    max a b < 0.005 ∧ {rest} + max (v+a) ((1+18*R)*v+b) < {z4} := restoreBound hc hr ht
example (t : ℝ) (ht : 40 ≤ t) : {start} * Real.exp (-{rate}*t) < {left} := decay ht
example (R : ℝ) (hr : R ∈ Ioc (0 : ℝ) {R}) : {move}/70 < {speed} ∧ {CM}*{speed} = {both} ∧
    {CM}*{rate} < 40-18 ∧ {CM}*{rate}*(1+18*R) < 18 ∧ {back1}+{noise}-40*{rest} = {back} ∧
    {rest}+{start} > {start} ∧ (0.055 : ℝ) + (0.300-{start}) < 0.100 := costs hr
example (k n b : ℝ) : fast k n b = k*{fast}+n*{i}+b := by unfold fast; ring
example (n C : ℝ) : cap n C = C+n*{cap} := by unfold cap; ring
example (k n : ℝ) : cost k n = k*{lost}+2*n*{ai} := by unfold cost; ring
example (t R b Q₀ Q₁ d w : ℝ) (hr : 0 < R) (hi : b ≤ 1.10) (h₀ : {q0} ≤ Q₀) (h₁ : Q₁ ≤ {q1})
    (l : d ≤ {leak}*t) (o : w ≤ ({V}/R)*t) (e : {leaf}*(b-1)+Q₁-Q₀ = -d-w) :
    {gap} ≤ ({V}/R+{leak})*t ∧ 0 < {gap}/({V}/R+{leak}) :=
  edge hr hi h₀ h₁ l o (by linarith)""".format(**x))
    out.append(f"""example (G : Graph Bool) (D : ℝ) (h : {five[5]} ≤ D)
    (b : {balance('G','Finset.univ',five,five[4])}) : False := five h b
example (R D : ℝ) (hr : 0 < R) (r : {x['remote']} ≤ R) (h : {four[5]} ≤ D)
    (b : {balance('(Pair.line R hr)','{true}',four,0)}) : False := fourRemote r h b
example (R D : ℝ) (hr : 0 < R) (b : {balance('(Pair.line R hr)','{true}',four,0)}) :
    (D-26)*({real(four[6])} - {x['V']}/R) < {real(four[7])} := remoteBound b""")
    return ('import Apply\nimport Balance\nimport Readout\nset_option maxRecDepth 8192\n'
            'open Resistive Set Form\n\n'+'\n'.join(out)+'\n')
