import csv
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"excess"))
from histories import balanced,verify_basis

PRICE = [tuple(map(int,s.split())) for s in (HERE.parent/"columns/table.txt").read_text().splitlines()]
SCALE = 512*10**9
LIMIT = 995*SCALE//1000
CELLS = 448*64
assert PRICE[-1]==(100000,SCALE)
assert all(i*50==v for i,(v,_) in enumerate(PRICE))
assert all(0<=a<=b for (_,a),(_,b) in zip(PRICE,PRICE[1:]))

def ceildiv(x,y):
    return -(-x//y)

def tariff(base,center,high,ratio,opening):
    u = base+center+high
    cut = min(len(PRICE)-1,ceildiv(u+1250,50))
    fixed = PRICE[cut][1]
    top = 2*CELLS-center+(1600 if opening else 0)
    assert 0<=top<=2*CELLS+1600
    slope = 0
    for e,v in PRICE[cut+1:ceildiv(base+3*CELLS+(9520 if opening else 0),50)+1]:
        gap = e-49-u
        if ratio*gap<=top*(ratio+1):
            s = ceildiv((v-fixed)*(ratio+1),ratio*gap**2)
        else:
            s = ceildiv(v-fixed,top**2+ratio*(gap-top)**2)
        slope = max(s,slope)
    return fixed,slope

def raw_line(trace,var):
    values = []
    for d in range(1,8):
        a,b = 2*d+1,512*d
        offset = b*d*d-a*(16*d-8)**2
        mean = ceildiv(a*trace+448*offset,b)
        values.append((mean,ceildiv(var*a*a,b*b)))
    return min((*values,(CELLS,0)))

def alternatives(base,low,mid,high,opening):
    _,_,_,lx,lb,_,_,_ = low
    _,t,q,_,_,moment,saving,cross = mid
    _,th,qh,*_ = high
    h = min(CELLS,ceildiv(3*th+37531648,126976))
    vh = 0 if h==CELLS else ceildiv(9*qh,126976**2)
    if opening:
        vh+=7+2*(isqrt(vh*7)+1)
    if moment:
        m,vy = 9632-saving,moment-saving**2
    else:
        m,vy = raw_line(t,q)
    assert 0<=m<=CELLS and vy>=0
    cs = isqrt(lx*vy)+1
    mixed = min(cs,cross+saving*lb) if moment else cs
    choices = []
    for cap in (0,1):
        center = (CELLS if cap else 9856)+m
        vs = vy if cap else lx+vy+2*mixed
        if opening:
            vs+=opening+ceildiv(2*(isqrt(vs)+1),1000)
        for d in (96,220):
            a,b = tariff(base,center,h,d,opening)
            choices.append((a,b*(vs+d*vh),cap,d,b,vs,vh))
    return choices

def optimize(options):
    p = F(1)
    for _ in range(10):
        policy = [min(row,key=lambda z:z[0]*p.numerator+z[1]*p.denominator) for row in options]
        a,v,n,*_ = map(sum,zip(*policy))
        if a>=LIMIT or v>=LIMIT-a:
            return a,v,n,F(1)
        rate = F(v,LIMIT-a)
        if rate==p:
            break
        assert rate<p
        p = rate
    return a,v,n,rate

def opening_inputs(name,raw,record):
    basis = Path(name+".basis").read_bytes()
    assert sha256(basis).hexdigest()==record["opening_basis"]
    rows = basis.decode().splitlines()
    inputs = []
    for b,row in enumerate(rows):
        values = memoryview(raw).cast("b")[131072*b:131072*(b+1)]
        mask,*labels = row.split()
        verify_basis(values,mask,list(map(int,labels)))
        digits = [list(balanced(x)) for x in values[:128]]
        weight = [1 if i%4==0 else 2 for i in range(128)]
        size = sum(w*w for w,k in zip(weight,mask) if k=="P")
        noise = ceildiv(1513*size,4)+1 if size else 0
        for j in range(8):
            charge = sum(w*(43 if k=="P" else 128 if k=="R" else 2*v[j]**2)
                         for w,k,v in zip(weight,mask,digits))
            inputs.append((ceildiv(charge,2),noise))
    assert len(inputs)==240
    return inputs

def fixed_energy(data,averaged):
    assert len(data)==12*512*128
    cells = memoryview(data).cast("b")
    totals = [0]*512
    for i in range(3312 if averaged else 3072,5712):
        totals[i%512]+=sum(x*x for x in cells[i*128:(i+1)*128])
    for j in range(80,272):
        totals[j]+=224
    return totals

def calculate(name,record):
    source = Path(name+".source").read_bytes()
    witness = Path(name+".bin").read_bytes()
    assert sha256(source).hexdigest()==record["source"]
    assert sha256(witness).hexdigest()==record["witness"]
    opening = opening_inputs(name,source,record)
    data = Path(name+".bounds").read_bytes()
    rows = [list(map(int,s.split())) for s in data.splitlines()]
    assert [r[0] for r in rows]==list(range(512))
    assert len({bool(r[5]) for r in rows})==1
    for averaged in (False,True):
        base = fixed_energy(witness,averaged)
        options = []
        for j in range(512):
            ids = [171*(j-i)%512 for i in range(3)]
            assert all((3*r+i)%512==j for i,r in enumerate(ids))
            c,noise = opening[j] if averaged and j<240 else (0,0)
            options.append(alternatives(base[j]+c,*(rows[k] for k in ids),noise))
        a,v,n,price = optimize(options)
        total = min(F(1),F(1000,995)*price+F(995,1000)**4096)
        yield ("averaged" if averaged else "given","residue" if rows[0][5] else "raw",n,a,v,
               ceildiv(10**6*price.numerator,price.denominator),
               ceildiv(10**6*total.numerator,total.denominator),sha256(data).hexdigest())

if __name__=="__main__":
    with (HERE.parent/"shifts/hashes.tsv").open() as f:
        cases = list(csv.DictReader(f,delimiter="\t"))
    print("case\tpoint\tmiddle\tcapped_low\tfixed\tpenalty\tproposal_ppm\tselected_ppm\tmoments_sha256")
    for record in cases:
        name = record["case"]
        for row in calculate(name,record):
            print(name,*row,sep="\t",flush=True)
