"""Produce kernel-checkable closed inequalities from the interval output."""
from pathlib import Path
from fractions import Fraction as F
from compare import ledger

S=2**128
def exact(x):
    k=F(float.fromhex(x))*S
    assert k.denominator==1
    return int(k)

def args(*xs):return ' '.join(f'({x})' if x<0 else str(x) for x in xs)
def micros(*xs):
    for x in xs:
        y=x*10**6
        assert y.denominator==1
        yield int(y)

def validate_band(a, l, e, lo, hi, el, eh):
    if not (a*S <= lo <= hi <= F('.728')*S and l*S <= el <= eh <= e*S):
        raise ValueError('device enclosure exceeds the claimed band')

def generate():
    cols=[[] for _ in range(32)]
    contacts=0
    margins=[]
    for ix,line in enumerate(Path("contacts.txt").read_text().splitlines()):
        step,i,total,n,*nums=line.split()
        st,f,nt,n=map(int,(step,i,total,n))
        assert (st,f)==divmod(ix,32) and 0<=n<=nt and nt>0
        row=tuple(map(exact,nums))
        start,end,rate,discard=row
        col=cols[f]
        assert start>=end>discard and (not col or start==col[-1][1])
        if col and st==32:assert start==end
        original=col[0][0] if col else start
        if end!=original:
            m=-rate-2*(start-end)
            assert m>0
            margins.append(m)
        contacts+=n
        col.append(row)
    old=Path('levels.csv').read_text().splitlines()[1:]
    assert len(old)==32
    out=[Path('Five.lean').read_text(),Path('Audit.lean').read_text(),'namespace Five']
    for i,col in enumerate(cols):
        assert len(col)==33
        k=exact(float(old[i].split(',')[2]).hex())
        first=col[0][0]
        assert 20*first>=20*k+S
        terms=',\n'.join('  ⟨'+', '.join(map(str,row))+'⟩' for row in col)
        out+= [f'def col{i} : List CellStep := [\n{terms}]',
               f'theorem face{i} : cellOK {args(k,first)} col{i} = true := by decide +kernel']
    lines=Path('bounds.txt').read_text().splitlines()
    assert len(lines)==33
    table=ledger()
    tests=[]
    for i,line in enumerate(lines):
        ix,*r=line.split()
        assert int(ix)==i and len(r)==4
        lo,hi,el,eh=map(exact,r)
        a,e,l=table[max(x for x in table if 2*x<=i)]
        validate_band(a,l,e,lo,hi,el,eh)
        tests.append('bandOK '+args(*micros(a,l,e),lo,hi,el,eh))
    # Only the last floor changes, using the same stage-32 enclosure.
    try:
        validate_band(F('.7106'),l,e,lo,hi,el,eh)
    except ValueError:
        print('Rejected terminal floor 0.7106 mA as expected')
    else:
        raise AssertionError('unexpected acceptance of the stronger floor')
    out+=['def ranges : Bool :=\n  '+' &&\n  '.join(tests),
          'theorem ranges_ok : ranges = true := by decide +kernel',
          '#print axioms ranges_ok','#print axioms face31','end Five']
    Path("Check.lean").write_text('\n'.join(out)+'\n')
    print('wall slices',32*33,'candidate contacts',contacts,'minimum drift slack >',
          (min(margins)*10**12-1)//S,'* 10^-12 mA')

if __name__=="__main__":generate()
