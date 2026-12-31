"""Exact proof arithmetic independent of Lean. All decimal strings denote rationals."""
import csv
from pathlib import Path
from fractions import Fraction as F
from math import factorial
if not __debug__:raise RuntimeError("Assertions required")
base=Path(__file__).resolve().parents[1]
def D(x):
    assert not isinstance(x,float)
    return F(x)
g=D("1.035")
def upper(v):
    n=-(-v*10**10//1)
    return ('-' if n<0 else '')+f'{abs(n)//10**10}.{abs(n)%10**10:010d}'
def tables():
    p=base/'capacity/evidence/ports.csv'
    assert p.read_bytes()==(base/'paper/data/ports.csv').read_bytes()
    port={r['quantity']:tuple(F(int(r[x]),10**9) for x in ['lower_nano','upper_nano'])
          for r in csv.DictReader(p.open())}
    def inside(key,a,b):
        l,h=port[key]
        assert D(a)<=l<=h<=D(b),key
    for side in "LH":
        for key in ("idle","rec"):
            inside(f"{key}_{side}_dd",".7977",".8623")
            inside(f"{key}_{side}_ds","-.000001",".000037665" if key=="idle" else ".000226152")
            inside(f"{key}_{side}_I",0,".000402" if key=="idle" else ".0022121")
        inside("ready_"+side,"-.055000001",".055000001")
        inside("recovery_"+side,"-.235000001",".235000001")
    inside('IH',"-.000507",".000001")
    inside('IL',0,"1.336")
    inside('plateau_IL',".20135","1.336")
    inside('below850_IL',0,"1.241")
    inside('signal',".531360803",2)
    inside('load',-1,".769066387")
    inside('zL',"-.370557001","1.191350479")
    for k,a in (("load_a",514),("load_b",166),("signal_a",522),("signal_b",0)):
        assert port[k][0]<=a<=port[k][1] and port[k][1]-port[k][0]<F(1,10**7)
    q={r["quantity"]:(D(r["lower"]),D(r["upper"])) for r in csv.DictReader(
        (base/'paper/data/residual.csv').open())}
    assert q==dict(qH=(D('-.3'),D('.08')),qL=(D('-.372494'),D('.079314')),
        qH_plat=(D('-.3'),D('-.197')),qL_plat=(D('-.372494'),D('-.206625')),
        I_at_clip=(0,D('.769066387')))
    for side in 'HL':
        a,b=q['q'+side]
        low,top=q['q'+side+'_plat']
        assert a==low<=top and D('.277')<=b-top<=D('.452')
        assert b-a<=D('.452') and top-low<=D('.166')
        if side=='H':
            assert b-a<=D('.380') and top-low<=D('.103')
    probe=(base/'resistive/src/probe.cpp').read_text()
    for z in ('inside(mixed,-590570000,887138000)','inside(keep,-227025000,660347221)',
              'if(p.id.hi>down(.769066387))keep.add(z)'):assert z in probe
    cov=(base/'capacity/evidence/coverage.txt').read_text()
    for s in ('selected   kept 344393 drift_checks 693292','ready      kept 242','active min diagonal slacks storage 2.381061822797524651917910887277685105800628662109375 line/device 0.412731852643306973416059690862311981618404388427734375'):assert s in cov
    assert sum(1 for l in cov.splitlines() if l.startswith('idle ') and 'min_margin' in l)==16
    assert all(D(l.split('min_margin ')[1].split()[0])>0 for l in cov.splitlines() if 'min_margin' in l)
    assert D('.079314')+D('.6604')+D('.59057')+D('.05')*D('.68')<D('1.365')
    assert D('.769066387')+D('.005')*D('.68')<D('.772467')
    assert D('.531360803')-D('.005')*D('.522')>D('.52875')
    assert (D('1.191350479')+D('.370557001')+D('.05'))*D('.522')<D('.842')
    A=D('.055000001')*D('.000037665')
    B=D('.235000001')*D('.000226152')
    assert 72*A<D('.00016') and 2*(24*A+12*B)<D('.0014')
    assert 36*D('.000402')<D('.01448')
    assert 24*D('.000402')+12*D('.0022121')<D('.0362')
    print('Checked public interfaces and local rounding.')
# n, min head, min remote, drop, above, activation band, keeper min/max (incl off leakage),
# head tracking width, remote tracking width, small-branch width, rise reference
specs={
'five':'5 4.47 0 .114 .890 .0101 .047 .055 .250 0 .005 .0101',
'shared':'5 2.80 2.80 .161 .846 .0101 .047 .056 .750 .750 .030 .0101',
'nine':'9 7.60 7.60 .153 .863 .005 .085 .094 .065 .065 .005 .005',
'twelve':'12 12.30 12.30 .160 .847 .00025 .081 .086 .065 .065 .005 .005',
}
def dual(k,n,head,far,f):
    if n!=5:return f,f,D('.452'),D('1.241'),D('.452'),D('1.241')
    # Selected low load is a convex combination of the compensator and raw bounds.
    def mix(a):return (D('.452')+a*D('.913'),D('1.241')-a*D('.468533'))
    if far>0:
        return f,f,*mix(D('.38')),*mix(D('.38'))
    if k==0:return f,D('.1501'),0,0,*mix(D('.88'))
    if k==1:return f,D('.1501'),D('.452'),D('1.336'),*mix(1)
    return D('.1501'),D('.1501'),*mix(1-D('1.2')/k),*mix(1)
def pair(b,c,p,q,t,u):
    assert p+q<0
    # normalize charges by 70/c. Witness interpolation also works if the stronger
    # voltage-dependent current support has different thresholds on the two taps.
    for rho in (0,D('1.4')):
        a=c+rho*p
        h=b+rho*q
        w=(h-a)/2 if h+a>0 else max(D(0),h)-max(D(0),a)
        cut=max(0,g*(h-w),g*(a+w))+D('.0001')
        s=max(t,u-w/70)
        z=s+w/70
        assert all(isinstance(x,F) for x in (w,cut,s,z))
        assert cut>0 and s>=t and z>=u
        assert cut/g>c+70*(z-s)+rho*p and cut/g>b+70*(s-z)+rho*q
        yield (max(s+(cut+b)/70,z+(cut+c)/70),rho,cut,s,z)
def verify(row,verbose=True):
    n,h,r,f,on,off,lo,hi,e,a,ew,up=map(D,row.split())
    n=int(n)
    assert n in (5,9,12) and 1-f<on<1 and f>D('.005')
    assert off>0 and up>=D('.005') and lo<hi and 0<ew<=e
    m=D('.01448'); rev=D('.000507')
    h0=D('.10016')+e
    h1=D('.00016')+a
    low,high=[],[]
    for k in range(n+1):
        t,u,w,x,y,z=dual(k,n,h,r,f)
        low.extend((v,k,R) for v,R,*_ in pair(h0+k*w,h1+(n-k)*y,
                     m+D('.01')+k*x-h,m+(n-k)*z-r,t,u))
        if n<12:
            high.extend((v,k,R) for v,R,*_ in pair(h0+k*D('.452'),h1+(n-k)*D('.452'),
                         D('.01')+rev*k-D('.041'),rev*(n-k)+D('.001'),up,up))
        else:
            B,C=h0+k*D('.452'),h1+(n-k)*D('.452')
            l=hi+D('.01')+rev*n
            assert D('82.6')*D('.095') < 70*(1+up-on)
            start=D('.001')+10*(l+D('.0001'))
            end=start+4*(l+D('.0001'))
            X=g*(end+C+D('1.652')*l)/(1+g)+D('.001')
            Y=g*(end+B+D('1.652')*l)/(1+g)+D('.001')
            assert end-X+C>=0 and end-Y+B>=0
            assert Y<start+D('.277')*k
            assert rev*n+D('.011')<D('.041')
            high.append((up+max(X+B,Y+C)/70,k,'edges'))
    # time-dependent cut at constant voltage references, physical fC
    def cut(B,C,p,q,speed=0,entry=0,time=0,asym=False,headstart=None):
        assert p+q+speed<0
        A=C+D('1.652')*max(0,p+speed)
        H=B+D('1.652')*max(0,q+speed)
        S=max(entry-speed*time,g*max(A,H)+D('.001'))
        if headstart is None:headstart=entry
        X=max(headstart-speed*time,g*(S+A)/(1+g)+D('.0001')) if asym else S
        assert 0<X<=S and X+speed*time>=headstart and S+speed*time>=entry
        assert X/g>S-X+A and S/g>H
        return S,X
    Hlist=[]
    for k in range(n+1):
        b=D('.10016')+ew+D('.103')*k
        c=D('.00016')+D('.103')*(n-k)
        p=m+D('.01')-lo
        if n==5:
            K=D('.240')
            E=D('1.18')
            assert off>=D('.005')
            assert K>140*(D('.005')-off)+10*(2*m+D('.065'))
            assert E/g>max(0,K-E+b+D('.277')*k)+D('1.652')*m
            assert E/g>max(0,K-E+c+D('.277')*(n-k))+D('1.652')*(D('.065')+m)
            S,X=cut(b,c,p,m,lo-D('.039'),E,70,True)
        elif n<12:
            assert off>=D('.005')
            S0=cut(b+D('.277')*k,c+D('.277')*(n-k),p,m)[0]
            S,X=cut(b,c,p,m,lo-D('.039'),S0,70,True)
        else:
            K=D('1.680')
            assert off<=D('.005') and D('82.6')*(D('.005')-off)<D('3.25')
            assert K>D('165.2')*(D('.005')-off)+10*(2*m+D('.060'))
            E=D('3.25')
            assert E/g>max(0,K-E+b+D('.277')*k)+D('1.652')*m
            assert E/g>max(0,K-E+c+D('.277')*(n-k))+D('1.652')*(D('.060')+m)
            S,X=cut(b,c,p,m,D('.041'),E,64,True)
            S,X=cut(b,c,p,m,D('.010'),S,6,True,X)
        Hlist.append((off+(X+b)/70,k))
    Llist=[]
    # relax each width separately to the common sum. Any extra low reduces
    # the total draw ceiling, both raw and with one signal support.
    l=hi+D('.01')+rev*n
    total=h0+h1+D('.452')*n
    # Normalize rise by the full upper endpoints for the first 10 ps.
    # Switching to smaller plateau upper endpoints can increase y.
    initial=D('165.2')*(D('1.005')-on)+D('.001')
    assert initial/g>total+D('1.652')*l and l>0
    entry=initial+total  # reserve for that single change of origin
    for many in (0,1):
        B=h0+h1+(D('.166')*n if many else D('.103')*n+D('.063'))
        # For a given singleton worst forcing <= l. The sum is strictly
        # smaller. Use l+v directly for each singleton.
        def whole(B,credit,start,time,v):
            assert v+l<credit
            return max(start-time*v,g*(B+D('1.652')*(l+v))+D('.001'))
        v=D('.52875')+D('.20135')*many-l-D('.0001')
        w=min(D('.12'),D('.20135')*(1+many)-l-D('.0001'))
        def trial(t):
            S=whole(B+D('.842'),D('.52875')+D('.20135')*many,entry+10*(l+D('.0001')),t,v)
            # use a final independent slower slope if needed
            T=whole(B,D('.20135')*(1+many),S+D('.842'),70-t,w)
            return on+(T+B)/70,t
        Llist.append(min(trial(t) for t in range(71)))
    if verbose:
        print('rows',n,'minimum drive',h,r,'maxima (V, split, normalized R) or (V, duration)')
        for key,ls in zip(('drop','rise','H drop','one L','many L'),(low,high,Hlist,Llist[:1],Llist[1:])):
            v,*idx=max(ls)
            print(f' {key:9} {upper(v)}',*[str(i) for i in idx])
    return max(low)[0],max(high)[0],max(Hlist)[0],max(x[0] for x in Llist)
def restart():
    b,c=D('.1014'),D('.0014')
    d=g*(b+c)/2
    # 18 mS offset pays for motion at far.
    assert 40*D('.00208')>D('.01')+D('.0362')+D('.0366')
    assert D('82.6')*D('.16')<22 and D('82.6')*D('.16')*D('1.36')<18
    v=D('.298')/sum(D('6.4')**i/factorial(i) for i in range(25))
    e=(b+d)/70
    z=(c+d)/70+D('.05')/70+D('.02')*D('.0366')
    print('return extra',upper(max(e,z)),'restart',upper(D('.00209')+max(e+v,z+D('1.36')*v)))
    assert D('.00209')+max(e+v,z+D('1.36')*v)<D('.005')
    # Once every row has returned to ready, tighten the comparison at t=16.
    def decay(x):
        return 1/sum(D(x)**i/factorial(i) for i in range(25))
    entry=D('.00209')+max(e,z)+D('.298')*D('1.36')*decay('2.56')
    assert entry<D('.0365')
    assert 40*D('.00110')>D('.01')+D('.01448')+D('.015')
    b,c=D('.10016'),D('.00016')
    d=g*(b+c)/2
    e=(d+b)/70
    z=(d+c)/70+D('.05')/70+D('.02')*D('.015')
    v=D('.0365')*decay('3.84')
    final=D('.00111')+max(e+v,z+D('1.36')*v)
    assert final<D('.0041')
    print('after ready, mV',upper(1000*entry),'after 40 ps, mV',upper(1000*final))
    return D('.0024')
def check():
    tables()
    err=restart()
    # V bounds printed in the README, in order min tap, max tap, min H, max L.
    claims={
        'five':'.7065 1.0670 .9721 .9290',
        'shared':'.7069 1.0831 .9718 .9276',
        'nine':'.7137 1.0973 .9717 .9253',
        'twelve':'.7068 1.0970 .97018 .9275',
    }
    readme=Path(__file__).with_name('README.md').read_text()
    rows=[line.strip('|').split('|') for line in readme.splitlines()
          if line.startswith(('| 5 ', '| 9 ', '| 12 '))]
    assert len(rows)==len(specs)
    for (name,row),fields in zip(specs.items(), rows):
        actual=[D(x) for x in fields[4].split('–')+fields[5:]]
        assert actual==list(map(D,claims[name].split())),name
        assert [D(x) for x in fields[1].split('+')]==list(map(D,row.split()[1:3]))
        assert int(fields[0].split()[0])==int(row.split()[0])
        d,u,h,l=verify(row)
        a,b,x,y=map(D,claims[name].split())
        assert 1-d>a and 1+u<b and 1-h>x and l<y,name
        assert d+err<D('.3') and d<D('.298') and u+err<D('.1') and h<D('.03') and l<D('.93'),name
    lim=D('4.464828')
    assert 2*D('.01448')+D('.01')+D('1.336')+4*D('.772467')==lim
    j=D('.01448')
    alpha=(2*j+D('.01')+5*D('1.241')-lim)/D('.468533')
    assert alpha>D('3.79')
    q=D('.35032')+5*D('.452')+D('1.4')*(j+4*D('1.241'))
    assert q+alpha*(D('.913')-D('1.4')*D('.468533'))>D('10.5')
    close=verify(specs['five'].replace('4.47','4.464829'),False)
    assert all(x<D(y) for x,y in zip(close,('.2976','.0976','.03','.93')))
    print('head-only static test fails at 4.464828, passes at 4.464829 mA')
if __name__=='__main__':check()
