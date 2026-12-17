from pathlib import Path
from array import array
from contextlib import redirect_stdout
from io import StringIO
from functools import lru_cache
import sys,subprocess
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parent/'moving'))
sys.path.insert(0,str(base.parent/'denseb'))
import rebuild
from rebuild import old,integer,parts,center,planes,reduced
q=old.q
def certificate(text):
    source=iter(text.splitlines())
    for line in source:
        kind,i,n=line.split()
        v={}
        for _ in range(int(n)):
            j,*x=map(int,next(source).split())
            assert 0<=j<1024 and j not in v and len(x)==128
            assert all(abs(z)<=q//2 for z in x) and any(x)
            v[j]=x
        yield kind,int(i),v

def rank(rows):
    basis={}
    for x in rows:
        for j in range(len(x)-1,-1,-1):
            c=x[j]
            if not c:continue
            if j not in basis:
                s=pow(c,-1,q)
                basis[j]=[v*s%q for v in x[:j+1]]
                break
            x=[(v-c*w)%q for v,w in zip(x,basis[j])]
    return len(basis)

def reconstruct(path,u):
    with redirect_stdout(StringIO()) as output:
        rebuild.verify(path,u,None)
    print(*output.getvalue().splitlines()[:3],sep='\n')
def prove(path,proof,u):
    rows=old.read(path,'s2')
    root=[tuple(map(int,s.split())) for s in Path('root').read_text().splitlines()]
    labels=sorted({b for b,k,s in root})
    assert [b%128 for b in labels]==list(range(29,35)) and len(set(b//128 for b in labels))==1
    strict={k for b,k,s in root}|{(11*b+d)//8 for b in labels for d in range(11)}
    active={b for b,r in enumerate(parts(rows,128*1024)) if any(r)}
    factors={}
    for b in labels:
        group=[(k,s) for a,k,s in root if b==a]
        t0=[center(sum(s*u[2048*k+i] for k,s in group)) for i in range(2048)]
        digits=planes(t0,8,11,256)
        for j,col in enumerate(parts(digits,256)):
            factors[88*(b%128)+j]=integer(col)
    assert len(factors)==528
    assert 1024*256*(q-1)**2<2**96
    def response(v,k):
        value=0
        for j,x in v.items():
            y=[-a for a in x[128-k:]]+x[:128-k]
            a=5120+j
            value+=(integer(y)*factors[a//2])<<(128*96*(a%2))
        w=old.terms(value,256)
        assert w.pop()==0
        return w
    @lru_cache(None)
    def entry(b,j):
        start=(1024*b+j)*128
        return integer(rows[start:start+128])
    def verify_image(v,target):
        x={j:integer(a) for j,a in v.items()}
        assert all(320+j//16 not in strict for j in x)
        for b in range(30):
            h=reduced(sum(entry(b,j)*a for j,a in x.items()),128)
            assert h==[int(b==target)]+[0]*127
    targets=set()
    pivots=[]
    controls=[]
    corrected=None
    for kind,i,v in certificate(proof):
        if kind=='kernel':
            assert v[i]==[1]+[0]*127
            verify_image(v,None)
            pivots.append(i)
            controls.extend(response(v,k) for k in range(128))
        elif kind=='right':
            verify_image(v,i)
            assert i not in targets
            targets.add(i)
        else:
            assert kind=='corrected' and i in active and corrected is None
            verify_image(v,i)
            assert not any(response(v,0))
            corrected=(i,v)
    assert active==targets and corrected is not None
    actual=rank(controls)
    assert actual==511
    print('Ring image targets',len(active),'kernel columns',pivots,'ordinary B0 rank',actual)
    print('Joint dimension',len(active)*128+actual)
    return corrected

def rerun(ref,u,target,v):
    changed=Path('changed')
    changed.mkdir(exist_ok=True)
    for j,x in v.items():
        h=(5120+j)*128
        for t,a in enumerate(x):u[h+t]=(u[h+t]+a)%q
    Path('alternate').write_bytes(u.tobytes())
    subprocess.run(['./dump','alternate',str(changed)],stdout=subprocess.DEVNULL,check=True)
    for name in ['s2','z2','t0','t1','e0','e1','e2','d0','d1','d2','out0','q1']:
        assert (changed/name).read_bytes()==(ref/name).read_bytes()
    t=old.read(ref,'t')
    t[(10*target+5)*128]=center(t[(10*target+5)*128]+1)
    assert t==old.read(changed,'t')
    reconstruct(changed,u)
    print('Matched earlier observations, changed exactly T2['+str(target)+',5] by the ring unit.')

if __name__=='__main__':
    src=Path('reference')
    u=array('I',Path('fixture').read_bytes())
    assert len(u)==2560*2048
    if '--prefix' in sys.argv:reconstruct(src,u)
    target,v=prove(src,Path('certificate').read_text(),u)
    if '--prefix' in sys.argv:rerun(src,u,target,v)
