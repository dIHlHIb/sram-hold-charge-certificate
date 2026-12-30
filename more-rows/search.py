"""Small numerical minimax search. No trajectories certify anything here.
Cost order is port count, then minimum guaranteed current with fixed tolerances.
Repeat analytic cut endpoints independently in ordinary floating point.
"""
from compare import specs,verify,D
from itertools import product
def scout(f,head,far,n,k,p,a,wh,wf):
    m=n-k
    if f>=.1501: fh=ff=f
    else: fh,ff=(.1501 if wh else f),(.1501 if wf else f)
    B=.10016+p+k*(.452+.913*wh)
    C=.00016+a+m*(.452+.913*wf)
    I=.02448+k*((1.241-.468533*wh) if fh>=.1501 else 1.336)-head
    J=.01448+m*((1.241-.468533*wf) if ff>=.1501 else 1.336)-far
    if I+J>=0:return 1
    worst=0
    for r in (0,1.4):
        # Feasibility to within 1e-4 fC on either cut.
        h=C+r*I; w=B+r*J
        s=max(0,(h+w)*.5)
        K=1.035*s+.0001
        worst=max(worst,fh+(B+K)/70,ff+(C+K)/70,
                  fh+(C+w-s+K)/70,ff+(B+h-s+K)/70)
    return worst

def optimize(f):
    # 5% mesh on both convex weights. The required driver is chosen
    # independently per split, then the maximum rating covers every split.
    rows=[]
    for k in range(6):
        best=(20,)
        for i,j in product(range(21 if k else 1),range(21 if k<5 else 1)):
            def drop(h):return scout(f,h,0,5,k,.25,0,i/20,j/20)
            if drop(min(8,best[0]))>=.2976:continue
            x,y=3.3,min(8,best[0])
            for _ in range(21):
                mid=(x+y)/2
                if drop(mid)>=.2976:x=mid
                else:y=mid
            best=min(best,(y,i,j))
        rows.append(best)
    print('saturation at',round(1-f,5),'V / required mA (dash means no witness through 8 mA)')
    print(' '.join('-' if x[0]>8 else '%.5f'%x[0] for x in rows))
    return rows
if __name__=='__main__':
    print('head selections 0..5')
    for f in (.1501,.13,.12,.114):
        rows=optimize(f)
    worst=max(rows)
    assert 4.464<worst[0]<4.47
    print('limiting split and weights',rows.index(worst),worst)
    gamma=D('1.035')
    cost=(1+gamma**2/(1+gamma))*(D('.10016')+13*D('.103'))
    assert cost>D('2.1')
    print('13 H, final plateau test floor fC',float(cost))
    print('equal ratings, raw 12-row two-tap family')
    for n in range(5,14):
        def bound(x):
            return max((scout(.16,x,x,n,k,.065,.065,0,0),k) for k in range(n+1))
        x,y=0,18
        for _ in range(25):
            m=(x+y)/2
            if bound(m)[0]<.2976:y=m
            else:x=m
        print(n,round(y,6),bound(y)[1])
    # Mutations deliberately remove an indispensable margin.
    for name,pos,value in [('five',1,'3.3'),('nine',2,'0'),('twelve',8,'.120'),
                           ('five',9,'1.4'),('twelve',10,'.7')]:
        fields=specs[name].split()
        fields[pos]=value
        try: result=verify(' '.join(fields),False)
        except AssertionError: pass
        else: assert any(a>=D(b) for a,b in zip(result,('.2976','.0976','.03','.93')))
        print('rejected',name,pos,value)
