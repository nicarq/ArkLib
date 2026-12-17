from fractions import Fraction as F
from itertools import combinations,product
from math import comb,factorial,isqrt
from pathlib import Path
import csv
import sys

from condition import CELLS,HERE,LIMIT,PRICE,fixed_energy,tariff
from opening import BIAS,LIMIT as MASS,Q,ideal_cell

sys.path.insert(0,str(HERE.parent/"digits"))
from spectrum import cos,digits,GRID

def layers():
    rank = 2**98
    forced = set()
    pieces = []
    tail = F(0)
    for k in range(31,0,-1):
        if not rank:
            break
        n = max(i for i in range(k,129) if comb(i,k)<=rank)
        count = comb(n,k)
        assert count<=rank<comb(n+1,k)
        pieces.append((n,k,forced))
        forced = forced|{n}
        rank -= count
        if n>=114:
            assert 1000*k>=239*n
        else:
            exponent = max(239*(114-n),239*114-1000*k)
            tail+=F(count,2**98)*F(239,1000)*F(11,4)**((exponent+999)//1000)
    assert rank==0 and len(pieces)==30
    assert pieces[0][:2]==(126,31) and 100*comb(126,31)>=88*2**98
    assert F(31,126)>=F(246,1000)
    assert exp_bounds(F(1))[1]<F(11,4) and tail<F(142,10**6)<F(1,6000)
    for size in (1,2):
        for subset in combinations(range(128),size):
            num = 0
            for n,k,fixed in pieces:
                if all(i<n or i in fixed for i in subset):
                    r = sum(i<n for i in subset)
                    num+=comb(n-r,k-r)
            assert num*4**size<=2**98

def cos_bound(i):
    if i%128==0:
        v = (GRID,0,-GRID,0)[i//128%4]
        return v,v
    return cos(i)

def exp_bounds(x):
    assert 0<=x<=1
    s = sum(x**i/factorial(i) for i in range(21))
    return s,s+x**21/factorial(21)/(1-x/22)

def phases():
    for d in range(65):
        a,b = cos_bound(2*d)
        assert a>=0
        loss = F(GRID-b,GRID)
        assert loss>=F(d*d,4096)
        for limit,rate in [(32,285),(48,266),(64,244)]:
            if d<=limit:
                assert loss>=F(rate*d*d,10**6)
        if d<=32:
            assert 10*(GRID-a)<=3*GRID
        if d<=16:
            assert F(a,GRID)>=F(99969,100000)**(d*d)
    for i,v in enumerate([0,76,292,617,1000,617,292,76]):
        assert 1000*max(map(abs,cos_bound(32*i)))<=(1000-v)*GRID
    assert F(88,100)/exp_bounds(F(49*36,10000))[0]+F(12,100)*exp_bounds(F(19*36,1000))[1]<1

def transform(v,k):
    def part(t):
        ends = [sorted(a*c for c in cos_bound(2*k*z+t)) for z,a in v]
        return tuple(map(sum,zip(*ends)))
    x,y = part(0),part(-128)
    r = max(map(abs,x))**2+max(map(abs,y))**2
    den = 2*128*GRID
    return F(isqrt(r-1)+1 if r else 0,den),F(x[1],den)

def even_spectrum(v):
    assert all(a==dict(v)[(-z)%256] for z,a in v)
    twice_cos = [(2,0),(0,1),(0,0),(0,-1),(-2,0),(0,-1),(0,0),(0,1)]
    for k,(r,s) in enumerate([(0,0),(-8,-4),(4,0),(-8,4),(2,0),(-8,4),(4,0),(-8,-4)]):
        for j,t in enumerate((r,s)):
            assert sum(a*twice_cos[(k*z//2)%8][j] for z,a in v)==512*t

def spectra():
    for p in (0,1):
        f = [(z,2*(digits(z)[0]**2-22+p)) for z in range(p,256,2)]
        g = [(z,2*digits(z)[1]**2-43) for z in range(p,256,2)]
        for seq,second,mx in [(f,420-84*p,1764),(g,F(1513,4),1807)]:
            assert sum(x for _,x in seq)==0
            assert sum(x*x for _,x in seq)==4*128*second
            assert max(x*x for _,x in seq)<=4*mx
        assert all(f[i][1]==f[i%8][1] for i in range(128))
        for k,cap in enumerate([0,14,4,3,2,3,4,14]):
            assert transform(f,16*k)[0]<=cap
        if p:
            assert sum(transform(f,16*k)[0] for k in range(1,8))<33
        else:
            even_spectrum(f)
        a = [transform(g,k)[0] for k in range(128)]
        assert a[0]==0 and 2*transform(g,1)[1]<=-26
        assert 2*max(a[1],a[-1])<=27 and 2*max(a[2],a[-2])<=7
        assert sum(a[3:-2])<=30 and sum(a[2:-1])<=37 and sum(a)<=63

def partial():
    assert Q==2**32-99 and BIAS==F(9,Q**4) and MASS==1200
    adjust = F(2**32,Q)**128
    assert (adjust-1)*157352+BIAS*(224*MASS)**2<=1
    assert F(224*64*99,2**32)+BIAS*224*MASS<=F(1,1000)
    tail = adjust*ideal_cell()[6]+BIAS*(224*MASS)**12
    assert tail*F(5**10,6**12*1600**10)<7

def packing():
    w = [1 if i%4==0 else 2 for i in range(128)]
    weights = [sum(w[i]*w[(i+t)%128] for i in range(128)) for t in range(128)]
    assert weights==[384 if i%4 else 416 for i in range(128)]
    assert 4*sum(weights)==448**2
    for x,y,h in product(range(-8,8),repeat=3):
        z = x+16*y+256*h
        assert digits(z)==(x,y)
        assert 126976*h*h<=3*z*z+83776
        for d in range(1,8):
            assert 512*d*(y*y-d*d)<=(2*d+1)*(z*z-(16*d-8)**2)

def histories(rows):
    for i,r in enumerate(rows[::2]):
        name = r["case"]
        if not Path(name+".source").exists():
            continue
        data = Path(name+".bin").read_bytes()
        remove = bytearray(data)
        remove[:3312*128] = bytes(3312*128)
        remove[5712*128:] = bytes((6144-5712)*128)
        assert fixed_energy(data,True)==fixed_energy(remove,True)
        block = memoryview(Path(name+".source").read_bytes()).cast("b")
        idx = (89*i+7)%512
        start = [(b*1024+idx+off)*128 for b in range(30) for off in (0,512)]
        def row(i,j):
            return [block[s+(j-k)%128]*(1 if k<=j else -1)
                    for s in start[i::2] for k in range(128)]
        def weight(j):
            return 2-int(j%4==0)
        trace = 0
        for b in range(30):
            v = [sum(weight(k+h)*block[s+k]**2 for s in start[2*b:2*b+2]
                     for k in range(128)) for h in range(4)]
            trace+=31*max(v)
        gram = 0
        for j in range(2):
            x = row(j,0)
            for k in range(2):
                for m in range(128):
                    y = row(k,m)
                    w = sum(weight(h)*weight(h+m) for h in range(128))
                    gram+=w*sum(a*b for a,b in zip(x,y))**2
        a,b,c,*_ = map(int,Path(name+".bounds").read_text().splitlines()[idx].split())
        assert (a,b,c)==(idx,trace,(gram+7)//8)

def costs():
    with (HERE/"results.tsv").open() as f:
        rows = list(csv.DictReader(f,delimiter="\t"))
    assert len(rows)==26 and len({r["case"] for r in rows})==13
    histories(rows)
    for r in rows:
        rate = F(int(r["penalty"]),LIMIT-int(r["fixed"]))
        fail = rate*F(200,199)+F(199,200)**4096
        for cap,v in [("proposal_ppm",rate),("selected_ppm",fail)]:
            assert int(r[cap])-1<10**6*v<=int(r[cap])
    for base,c,h,d,p in product((0,25000,52000,100000),(9856,19488,2*CELLS),(0,4000),(96,220),(0,1)):
        a,b = tariff(base,c,h,d,p)
        u = base+c+h
        t = 2*CELLS-c+1600*p
        for e,cost in PRICE:
            if cost<=a or e-49>base+3*CELLS+9520*p:
                continue
            g = e-49-u
            assert g>0
            y = max(F(g,1+d),g-t)
            assert cost<=a+b*((g-y)**2+d*y*y)

if __name__=="__main__":
    layers()
    phases()
    spectra()
    partial()
    packing()
    costs()
    print("Verified layer inclusions, trigonometric intervals, both digit spectra, point corrections, packing, prices and rounding.")
