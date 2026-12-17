from prefix import verify, Path, old, integer, parts, center, planes, reduced, array
from functools import lru_cache
import subprocess, sys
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

def prove(path,proof,u,row):
    rows=old.read(path,'s2')
    root=[tuple(map(int,s.split())) for s in Path('root').read_text().splitlines()]
    labels=sorted({b for b,k,s in root})
    assert labels==list(range(800,806))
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
    if row==1:
        strict.update(range(4))
        strict.update([6*k for b,k,s in root])
        strict.update((11*b+d)//8%256 for b in labels for d in range(11))
        t1=old.read(path,'t1')
        factors={}
        for b in range(55,82):
            digits=planes(t1[2048*b:2048*(b+1)],16,8,256)
            for j,col in enumerate(parts(digits,256)):
                factors[64*(b-55)+j]=integer(col)
    assert 1024*256*(q-1)**2<2**96
    def response(v,k):
        value=0
        for j,x in v.items():
            y=[-a for a in x[128-k:]]+x[:128-k]
            a=1024*row+j
            value+=(integer(y)*factors.get(a//2,0))<<(128*96*(a%2))
        w=old.terms(value,256)
        assert w.pop()==0
        return w
    @lru_cache(None)
    def entry(b,j):
        start=(1024*b+j)*128
        return integer(rows[start:start+128])
    def verify_image(v,target):
        x={j:integer(a) for j,a in v.items()}
        assert all(64*row+j//16 not in strict for j in x)
        for b in range(30):
            h=reduced(sum(entry(b,j)*a for j,a in x.items()),128)
            assert h==[int(b==target)]+[0]*127
    disturbed=[]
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
            if any(response(v,0)):disturbed.append(i)
        else:
            assert kind=='corrected' and i in active and corrected is None
            verify_image(v,i)
            assert not any(response(v,0))
            corrected=(i,v)
    assert active==targets and corrected is not None
    actual=rank(controls)
    assert actual==511
    print('Row',row,'uncorrected lifts affecting earlier product',disturbed)
    print('Ring image targets',len(active),'kernel columns',pivots,'ordinary rank',actual)
    print('Joint dimension',len(active)*128+actual)
    return corrected

def rerun(ref,u,row,target,v):
    u=u[:]
    changed=Path('changed')
    changed.mkdir(exist_ok=True)
    for j,x in v.items():
        h=(1024*row+j)*128
        for t,a in enumerate(x):u[h+t]=(u[h+t]+a)%q
    Path('alternate').write_bytes(u.tobytes())
    subprocess.run(['./dump','alternate',str(changed)],stdout=subprocess.DEVNULL,check=True)
    for name in ['s2','z2','t0','t1','e0','e1','e2','d0','d1','d2','out0','q1']:
        assert (changed/name).read_bytes()==(ref/name).read_bytes()
    t=old.read(ref,'t')
    t[(10*target+row)*128]=center(t[(10*target+row)*128]+1)
    assert t==old.read(changed,'t')
    verify(changed,u)
    print(f'Matched all earlier observations. Only T2[{target},{row}] changed by 1.',flush=True)


if __name__=='__main__':
    src=Path('reference')
    u=array('I',Path('fixture').read_bytes())
    assert len(u)==2560*2048
    verify(src,u)
    for row in map(int,sys.argv[1:]):
        i,v=prove(src,Path(f'witness{row}').read_text(),u,row)
        rerun(src,u,row,i,v)
