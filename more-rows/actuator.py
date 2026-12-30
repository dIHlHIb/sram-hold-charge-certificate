"""Check the complete example against the command and tracking requirements."""
from pathlib import Path
from compare import D,specs
# knee endpoints, on conductance, Bmin,Bmax, keeper parameters, maximum lag
examples={
 'five':'.8863 .8873 .8887 .8897 40 4.43 4.8 4.9 .047 .054 .00030 .045',
 'shared':'.8395 .8415 .8435 .8455 18 2.80 2.89 4.9 .047 .054 .00030 .25',
 'nine':'.848 .852 .858 .862 51 7.60 8 19 .085 .092 .00025 .0075',
 'twelve':'.8405 .8425 .8445 .8465 78 12.30 12.80 380 .081 .084 .00002 .005',
}
readme=Path(__file__).with_name('README.md').read_text()
rows=[line.strip('|').split('|') for line in readme.splitlines()
      if line.startswith(('| 5 ', '| 9 ', '| 12 '))]
assert len(rows)==len(examples)
for (key,row),fields in zip(examples.items(),rows):
    n,h,r,f,on,off,lo,hi,e,a,ew,up=map(D,specs[key].split())
    x,y,u,v,G,L,H,g,k,K,d,t=map(D,row.split())
    eps=D('.0001'); leak=D('.0005')
    assert 1-f+eps<=x<y<u<v<=on-eps
    assert g*(up-eps-d)>=D('.043') and -D('.043')+leak<=-D('.041')
    assert g*(off-(eps/10 if n==12 else eps)-d)>=lo and k>=lo and k<=K
    assert min(G*(f-eps),L)>=r and min(G*(f-eps),L)+lo>=h
    assert f-eps>off and K+leak+(D('.001') if r>0 else 0)<=hi
    assert t*(H+leak+K+D('.05'))<=e and t*(K+D('.05'))<=ew
    if r>0:assert t*(H+leak)<=a
    peak=(H+leak)*(2 if r>0 else 1)+K
    assert peak<=D(fields[2]) and t==D(fields[3])
    assert 0<=t and L<=H and k==lo and D('.05')<= (D('.055') if n==5 else D('.050'))
    print(key,'peak positive mA <=',float(peak),'head tracking fC <=',float(t*(H+leak+K+D('.05'))))
