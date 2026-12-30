"""Exact independent test of the two charge comparisons. No binary floats."""
from fractions import Fraction as F
from math import factorial
import re
from pathlib import Path

def q(s): return F(str(s))
def taylor(x):
    assert x>0
    return sum(x**j/factorial(j) for j in range(7))

def ledger():
    m=re.search(r'const Limit levels\[\]=\{(.*?)\};',Path('certificate.cpp').read_text(),re.S)
    rows=[tuple(map(q,r.split(','))) for r in re.findall(r'\{([^{}]+)\}',m[1])]
    assert [s for s,*_ in rows]==[0,2,4,6,8,10,11,16,22,32]
    table={s/2:(a,e,l) for s,a,e,l in rows}
    # Match the proof's printed bands and the order used by Five.lean.
    proof=Path('PROOF.md').read_text(encoding='utf-8').replace('−','-')
    printed=proof.split('|---:|---:|---:|---:|')[1].strip().split('\n\n')[0]
    values=[tuple(map(q,line.strip('|').split('|'))) for line in printed.splitlines()]
    assert values==[(s/2,a,l,e) for s,a,e,l in rows], 'proof and interval tables differ'
    return table

def check(M=q('3.300'), speak=False):
    assert 70-q('.7977')==q('69.2023') and 70-5*q('.7977')==q('66.0115')
    assert 70+5*q('.0646')<q('1.035')*70<=q('82.6')
    assert q('.01') < 10 and 80 < 84 <= 80 + 4
    assert 10*q('.005')<=q('.05') and 10*q('.01')<=q('.10')
    r=F(5,7)
    h=q('.03')
    w=50*(q('1.1')-q('.7'))
    ramp=q('.01')
    dhead=q('.061')
    pweak=q('.06')-q('.01')
    post=M-q('.01')
    # X, Z, X+Z, X-Z after the initial rise. Only the memory
    # cases use the launch lower bounds.
    assert q('20.76')-(dhead+w)*ramp>q('13.33')
    assert q('20.82')+q('21.4')+(post+15)*ramp<q('44.1')
    assert 2*(q('21.4')+(w+15)*ramp)-q('1.6')<q('44.1')
    assert q('20.76')+21-(dhead+15)*ramp>41
    assert q('20.76')-q('21.4')-(dhead+2*w+15)*ramp>-q('1.6')
    # G=X-Z, S=X+Z. Early guards W and g for S and 2Z+g.
    tab=ledger()
    assert q('.728')*5+q('.164')*5*q('.4')+dhead<q('4.1')
    assert (41-q('4.1')*3-q('1.6'))/2>q('13.33')
    W,g=q('44.1'),-q('1.6')
    for i in range(6):
        a,e,_=tab[i]
        speed=q('3.2') if i<2 else q('3.3')
        rise=q('.60') if i<2 else q('.40') if i==2 else q('.28')
        dt=q('.5') if i==5 else F(1)
        W-=speed*dt;g+=rise*dt
        assert W+g>2*q('13.33') and speed>rise
        assert 5*a-pweak>speed
        assert 10*a-2*r*(g+e+h)>speed+rise
        assert 5*a-dhead-2*r*(g+e+h)>rise
        if i>=3:
            assert 5*a-post>=q('.22')
        if speak: print('a',i+dt,'W',W,'g',g)
    assert W==q('26.15') and g==q('.70')
    assert q('.28')>q('.22') and 2*q('13.33')-q('.22')*q('2.5')<W
    # Y=X+rho Z. The coefficient leaves a common negative
    # multiple of b0-.7 and b1-.7 in its derivative.
    rho=100/(100+5*q('.164'))
    k=(1-rho)*r
    assert 50*(1-rho)==5*rho*q('.164')-50*(1-rho) and 0<rho<1
    y=q('26.16')
    assert W-(1-rho)*tab[q('5.5')][2]<y
    for a0,dt,y1 in [('5.5','2.5','25.263'),('8','3','24.176'),('11','5','22.382'),('16','58','4.82')]:
        a,e,_=tab[q(a0)]
        d=rho*5*a-post-k*(e+h)
        assert d>0 and (k*y+d)<(k*q(y1)+d)*taylor(k*q(dt))
        y=q(y1)
        if speak: print('a',q(a0)+q(dt),'Y <',y)
    # Last 5.99 ps, bound Z by a moving line plus a decaying remainder.
    zt=q('5.99')
    assert zt+74+ramp==80
    assert y+h<5*rho
    assert q('3.4')+q('.24')*zt>y and d+k*q('3.4')>q('.24')
    assert r*(1+rho)>q('1.42') and (1+rho)*q('.121')>q('.24')
    assert r*(q('3.4')+h+e)-5*a < -q('.121')
    assert F(5)/taylor(q('1.42')*zt)<q('.004')<tab[16][2]
    if speak: print('80 ps  Z < 0.004  versus  Z >=',tab[16][2])

if __name__=='__main__':
    if not __debug__: raise SystemExit('use assertions')
    check(speak=True)
    try: check(q('3.4'))
    except AssertionError: print('inequalities reject a relaxed supply bound as expected')
    else: raise AssertionError('missing negative control')
