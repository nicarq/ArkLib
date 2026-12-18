from functools import cache
from hashlib import sha256
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"overlap"))
from scalar import majorant
from energy import UNIT, SCALE, ceildiv
from admission import cylinders

MASS = 1<<98
UNIFORM = comb(126,31)
SLACK = 1<<20
END = 560
SLICES = tuple(cylinders(128,31,MASS))


@cache
def hyper(m):
    assert 0<=m<=126
    law = tuple(comb(m,t)*comb(126-m,31-t) for t in range(32))
    assert sum(law)==UNIFORM
    return law


def actual(prefix,back,high):
    assert 0<=prefix<=123 and 0<=back<=3 and high in (0,1)
    active = set(range(prefix))|set(range(123,123+back))
    if high:
        active.add(126)
    law = [0]*32
    for n,k,forced in SLICES:
        u = sum(j<n for j in active)
        s = len(active.intersection(forced))
        for t in range(max(0,k+u-n),min(u,k)+1):
            law[s+t]+=comb(u,t)*comb(n-u,k-t)
    assert sum(law)==MASS
    return law


def one_row(cost):
    assert len(SLICES)==30 and SLICES[0][:2]==(126,31)
    assert all(n<=122 and 126 in f for n,k,f in SLICES[1:])
    assert sum(comb(n,k) for n,k,f in SLICES)==MASS
    shifts = [cost[j:j+32] for j in range(342)]
    assert all(len(x)==32 for x in shifts)
    checked = 0
    peak = 0
    for back in range(4):
        for high in range(2):
            numerator = back+5*high
            for prefix in range(124):
                m = prefix+back+high
                if m==0 or m==127:
                    assert actual(prefix,back,high)[31 if m else 0]==MASS
                    continue
                weights = [(10*UNIFORM)*z-MASS*((10-numerator)*x+numerator*y)
                           for z,x,y in zip(actual(prefix,back,high),hyper(m),hyper(m-1),strict=True)]
                assert sum(weights)==0
                worst = max(sum(a*b for a,b in zip(weights,h,strict=True)) for h in shifts)
                peak=max(peak,ceildiv(worst,10*UNIFORM*MASS))
                checked+=len(shifts)
    assert 0<peak<=SLACK
    print("colex slices, shift inequalities, maximum upward slack, allowed",len(SLICES),checked,peak,SLACK)


def product(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j]+=x*y
    return c


def balance():
    pairs = 0
    for a in range(127):
        for b in range(a+1,127):
            before = product(hyper(a),hyper(b))
            after = product(hyper(a+1),hyper(b-1))
            mass = hinge = 0
            for x,y in zip(reversed(before),reversed(after),strict=True):
                mass+=y-x
                hinge+=mass
                assert hinge>=0
            assert mass==hinge==0
            pairs+=1
    assert pairs==8001
    print("unequal row pairs, strict gap at least two",pairs,pairs-126)


def balanced(cost):
    values = []
    for m in range(END+1):
        counts = [1]
        for j in range(12):
            counts = product(counts,hyper((m+j)//12))
        assert len(counts)==373 and sum(counts)==UNIFORM**12
        values.append(sum(a*b for a,b in zip(counts,cost[:373],strict=True)))
    assert all(0<=b-a<=c-b for a,b,c in zip(values,values[1:],values[2:]))
    return values


def activations(cost):
    values = balanced(cost)
    out = [0]
    for m in range(1,END+1):
        width = min(m,24)
        den = 1280*width
        loss = 18*m
        assert 0<loss<=den
        total = (den-loss)*values[m]+loss*values[m-width]+12*SLACK*den*UNIFORM**12
        out.append(ceildiv(total*128*SCALE,den*UNIT*UNIFORM**12))
    assert out[-1]>=SCALE and all(x<=y for x,y in zip(out,out[1:]))
    return out


def build():
    cost = majorant(Path("signs.txt"))
    assert all(0<=b-a<=c-b for a,b,c in zip(cost,cost[1:],cost[2:]))
    one_row(cost)
    balance()
    old = dict(tuple(map(int,row.split())) for row in (ROOT/"overlap/steps.txt").read_text().splitlines())
    result = activations(cost)
    clean = []
    for e in range(0,END*256,50):
        m,r = divmod(e,256)
        price = ceildiv((256-r)*result[m]+r*result[m+1],256)
        clean.append(min(price,old.get(e,SCALE)))
    assert clean[-1]==SCALE
    assert all(x<=y for x,y in zip(clean,clean[1:]))
    first = clean.index(SCALE)
    print("first capped energy",50*first)
    for e in (40000,45000,48000,50000,51500,52000,54000,60000,80000,104000,110000,125000,140000):
        print("energy, previous, new",e,old.get(e,SCALE),clean[e//50])
    steps = Path("levels.txt")
    steps.write_text("".join(f"{i*50} {x}\n" for i,x in enumerate(clean[:first+1])))
    print("table digest",sha256(steps.read_bytes()).hexdigest())


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    build()
