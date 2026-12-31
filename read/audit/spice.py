"""Foreground ngspice comparison. No model card is written or embedded here."""
from pathlib import Path
import hashlib, math, os, re, subprocess, sys, tempfile

def model(path):
    raw=Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() not in ('67416a8a667c8e78398de4fc5500bb76cac63bb632de0cc0d3d5d49747d0a183', 'c9ed2e513523c57a76912a35b2860cb85e4aaa3402b69757d84efa9cc2fb8410'):
        raise ValueError('For simulation supply the original PTM 45 HP v4.0 file.')
    s=raw.decode()
    for key,new in [('version','4.8.0 cvchargemod=1'),('rbodymod','0'),('rgatemod','0')]:
        s,n=re.subn(r'(?i)\b'+key+r'\s*=\s*\S+',key+'='+new,s)
        if n!=2: raise ValueError(key)
    return s

# NH PH AH NL PL AL. H and L always refer to the cell's high and low nodes.
cases={'nominal':[0]*6, 'weak':[30,30,-30,-30,-30,-30],
       'disturb':[30,30,-30,-30,-30,30], 'fast':[-30,-30,30,30,30,30]}

def cell(out,i,offsets,reverse,wl,noise):
    h,l='h'+str(i),'l'+str(i)
    bh,bl=('bl','bh') if reverse else ('bh','bl')
    out.extend([f'.ic v({h})=1 v({l})=0', f'Ch{i} {h} 0 .2f', f'Cl{i} {l} 0 .2f'])
    for k,(d,g,s,b) in enumerate([(h,l,'0','0'),(h,l,'vdd','vdd'),(bh,wl,h,'0'),
                                  (l,h,'0','0'),(l,h,'vdd','vdd'),(bl,wl,l,'0')]):
        name=str(6*i+k)
        typ='pmos' if b=='vdd' else 'nmos'
        out.append(f'Vg{name} g{name} {g} {offsets[k]}m')
        out.append(f'M{name} {d} g{name} {s} {b} {typ} w=1u l=45n ad=1e-13 as=1.1e-13 pd=1.3u ps=1.2u')
    out.extend([f'Ih{i} {h} 0 {noise}', f'Il{i} 0 {l} {noise}'])

def simulate(models,rows,cap=100,step=50,rise=10,plateau=1,stop=40,delay=0,
             skew=0,drain=0,off=None,again=None,conductance=25):
    # bh, bl use the first selected row's orientation throughout.
    ramp=f'{delay}p 0 ' if delay else ''
    fall=f' {off-4}p {plateau} {off}p 0' if off else ''
    out=['Loaded 6T read',models,'Vdd vdd 0 1',
         f'Vwl wl 0 PWL(0 0 {ramp}{rise}p {plateau}{fall})',
         f'Cbh bh 0 {cap}f',f'Cbl bl 0 {cap}f',
         f'.ic v(bh)={1-skew} v(bl)={1+skew}',
         f'Inh bh 0 {drain}u',f'Inl 0 bl {drain}u']
    if off:
        # Resolve the precharge transitions with explicit time breakpoints.
        # The 2 fs conductance ramps are a simulator approximation.
        disable=f' {again-.002}p 1 {again}p 0' if again else ''
        out.append(f'Vpre ctl 0 PWL(0 0 {off}p 0 {off+.002}p 1{disable})')
        for line in ('bh','bl'):
            out.append(f'Bpre{line} {line} 0 I={conductance}m*V(ctl)*(v({line})-1)')
    if again:
        out.append(f'Vwl1 wl1 0 PWL(0 0 {again}p 0 {again+10}p {plateau} {again+40}p {plateau} {again+44}p 0)')
    for i,(offset,rev,noise) in enumerate(rows):
        gate='wl' if not i else ('wl1' if i==1 and again else '0')
        cell(out,i,offset,rev,gate,noise)
    nodes='v(bh) v(bl) '+' '.join(f'v(h{i}) v(l{i})' for i in range(len(rows)))
    out+=['.temp 27','.options klu method=trap reltol=1e-5 abstol=1e-12 vntol=1e-8 chgtol=1e-17 gmin=1e-15 bypass=0',
          '.save '+nodes,f'.tran {step}f {stop}p 0 {step}f','.control','set numdgt=14','set wr_singlescale',
          'run','wrdata trace.dat '+nodes,'quit','.endc','.end']
    with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as tmp:
        p=subprocess.run(['ngspice','-n','-b'],input='\n'.join(out)+'\n',cwd=tmp,
                         capture_output=True,text=True,timeout=480)
        file=Path(tmp,'trace.dat')
        if p.returncode or not file.exists() or 'aborted' in (p.stdout+p.stderr).lower():
            raise RuntimeError('ngspice failed, code '+str(p.returncode))
        if 'error' in p.stderr.lower() or 'warning' in p.stderr.lower():
            raise RuntimeError('ngspice reported an error or warning')
        trace=[]
        for line in file.open():
            t,bh,bl,*v=map(float,line.split())
            if len(v)!=2*len(rows) or not all(map(math.isfinite,[t,bh,bl]+v)): raise ValueError('trace')
            trace.append((t*1e12,(bh-bl)*1000,bh,bl,min(v[::2]),max(v[1::2]),max(v[::2]),min(v[1::2])))
        if max(abs(trace[0][j]-v) for j,v in enumerate([1-skew,1+skew,1,0,1,0],2))>1e-6: raise ValueError('initial voltages')
        if trace[0][0]!=0 or abs(trace[-1][0]-stop)>1e-5: raise ValueError('time')
        return trace

def at(trace,t,col=1):
    for a,b in zip(trace,trace[1:]):
        if a[0]<=t<=b[0]+1e-8:
            return a[col]+(t-a[0])/(b[0]-a[0])*(b[col]-a[col])
    raise ValueError(t)

def crossing(trace):
    for a,b in zip(trace,trace[1:]):
        if a[1]<50<=b[1]: return a[0]+(50-a[1])/(b[1]-a[1])*(b[0]-a[0])
    return math.inf
