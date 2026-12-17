from hashlib import sha256
from math import isqrt
from prices import *
import json

sys.path.insert(0,str(HERE.parent/"pivots"))
from windows import tests

PIVOT = dict(signed={15,23,27,28,29},dense={15,23,27,28,29},single={29},
             left={15,23,27,29},right={28,29},zero={15,27,28,29})
CASES = [*PIVOT,"scatter6","scatter56","constant","alternating","field"]
PAIR = {11*512+j for j in (*range(80,144),*range(208,240))}

def verify_layout():
    assert PAIR==set(range(5712,5776))|set(range(5840,5872))
    occupants=[[] for _ in range(512)]
    for u in range(300):
        for d in range(8):
            slot=3312+8*u+d
            occupants[slot%512].append((u%10,d))
            assert slot not in PAIR and 6<=slot//512<=11
    for i in range(0,512,16):
        rows=[a for column in (occupants[i],occupants[i+8]) for a,_ in column]
        assert len(rows)==len(set(rows))
    for column in occupants:
        assert len(set(a for a,d in column))==len(column)<=5
        assert len({d for a,d in column})==1

def energy(name):
    data=Path(name+".bin").read_bytes()
    x=memoryview(data).cast("b")
    assert len(x)==12*512*128 and max(map(abs,x))<=16
    values=[sum(v*v for v in x[s:s+128]) for s in range(0,len(x),128)]
    assert all(v<=14336 for v in values)
    assert all(v<=224 for v in values[5712:]) and sum(values[5904:])==0
    return sha256(data).hexdigest(),values

def masks(name):
    lines=Path(name+".free").read_text().splitlines()
    seen=set()
    for line in lines:
        b,a,j=map(int,line.split())
        assert 0<=b<30 and 0<=a<10 and 0<=j<1024
        assert 10*b+a not in seen
        seen.add(10*b+a)
    return seen

def profile(values,keep):
    v=values.copy()
    for s in PAIR:
        v[s]=224
    counts=[0]*512
    for u in keep:
        assert 0<=u<300
        for s in range(3312+8*u,3320+8*u):
            counts[s%512]+=1
            v[s]=0
    return [(counts[j],sum(v[j::512])) for j in range(512)]

def ceil_root(x,k):
    assert x>=0 and k>0
    v=ceil(x)
    while k%2==0:
        v=isqrt(v-1)+1 if v else 0
        k//=2
    assert k==1
    return v

@lru_cache(None)
def column(table,n,base,k):
    law=distribution(table,n,base)
    moment=F(sum(w*v**k for v,w in law),sum(w for v,w in law))
    assert n<=5
    exact=moment*F(Q,Q-99*128*n)
    r=min(SCALE,ceil_root(exact,k))
    assert (r-1)**k<exact and (r==SCALE or exact<=r**k)
    return r

def marginal(profile,table,k):
    score=sum(column(table,n,base,k) for n,base in profile)
    return min(F(1),F(score,SCALE))

def group_norm(profile,table,k=ORDER):
    score=0
    for start in range(0,512,16):
        group=profile[start:start+16]
        assert all(len({n for n,_ in group[j:j+8]})==1 for j in (0,8))
        value=integer_moment(group,table,k)
        score+=ceil_root(value,k)
    return min(F(1),F(score,SCALE))

def ppm(x):
    return ceil(x*10**6)

def certify(table):
    print("case images fixed_ppm fixed_b32 fixed_b4096 col_ppm col_norm32_ppm col_b32 group_norm32_ppm group_b32 joint joint_ppm joint_b32".replace(" ","\t"))
    profiles={}
    for name in CASES:
        digest,values=energy(name)
        keep=masks(name)
        point=profile(values,set())
        exterior=profile(values,keep)
        if name in {"constant","alternating","field"}:
            shifted,other=energy(name+"-shift")
            assert shifted!=digest and len(keep)==180
            assert keep=={10*b+a for b in range(30) for a in range(4,10)}
            assert profile(other,keep)==exterior
            assert profile(other,keep-{min(keep)})!=profile(values,keep-{min(keep)})
        exact=costs(point,table,1)[1]
        m1=marginal(exterior,table,1)
        m32=marginal(exterior,table,32)
        assert m1<=m32
        paired=group_norm(exterior,table)
        out=[name,len(keep),ppm(exact),bits(exact**32),bits(exact**4096),
             ppm(m1),ppm(m32),bits(m32**32),ppm(paired),bits(paired**32)]
        profiles[name]={"sha256":digest,"columns":exterior}
        if name in PIVOT:
            images={10*w.source+w.output for w in tests() if w.source in PIVOT[name]}
            assert images<=keep
            joint=profile(values,images)
            bound=costs(joint,table)
            assert bound[1]>=0 and bound[-1]>0
            out.extend([len(images),ppm(bound[1]),bits(bound[-1])])
            profiles[name]["joint"]=joint
        else:
            out+=["-"]*3
        print(*out,sep="\t",flush=True)
    Path("profiles.json").write_text(json.dumps(profiles,separators=(",",":"))+"\n")

if __name__=="__main__":
    verify_layout()
    certify(tuple(read_prices()))
