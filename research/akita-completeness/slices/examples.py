from math import ceil, isqrt
from pathlib import Path
from prices_full import ROOT, F, MAX, TYPES, UNIT, TAIL, t, moments, capacity, kind, tariff, baseline
from cubic import bounds, digest
from flexible import records


def checked_cells(name):
    if name in ("constant","alternating","field"):
        previous = records(ROOT/"shifts/hashes.tsv")[name]
        for ext,key in ((".source","source"),(".bin","witness"),(".basis","opening_basis")):
            assert digest(name+ext)==previous[key]
        data = memoryview(Path(name+".bin").read_bytes()).cast("b")
        assert len(data)==12*512*128
        return [sum(x*x for x in data[j*128:j*128+128]) for j in range(3312,5712)]
    inventory = (ROOT/"score/examples.log").read_text().splitlines()
    for ext in ("source","images","basis","bounds","trace","harm","trip","par"):
        assert f"{name} {ext} {digest(name+'.'+ext)}" in inventory
    return [int(x) for x in Path(name+".images").read_text().splitlines()]


def cost_ratio(data,i,usable,blind):
    j,u,v,w = data
    base,width,m,k = TYPES[i]
    assert width>0 and m>=4
    if blind and j<32:
        u+=MAX
    need = UNIT*v+k*(w+max(0,u-base))**4
    if usable:
        root = isqrt(129793*v)
        adjusted = v+ceil(F(129793,96**2))+ceil(F(2*(root+1),96))
        need=min(need,UNIT*adjusted+k*(w+max(0,u-200-base))**4)
    return F(need,capacity(i))


def evaluate(name):
    cells = checked_cells(name)
    assert len(cells)==2400 and 0<=min(cells)<=max(cells)<=MAX
    diff = [tuple(map(int,line.split())) for line in Path(name+".min").read_text().splitlines()]
    assert len(diff)==512 and all(r==i for i,(r,a,b) in enumerate(diff))
    lo = tuple(min(col) for col in tuple(zip(*diff))[1:])
    assert min(lo)>=500
    rows = list(bounds(name))
    assert [r[0] for r in rows]==list(range(512))
    print(name,"minimum pair and quadruple weights",*lo,"checks",digest(name+".min"))
    total = 0
    penalty = F(0)
    for i,x in enumerate(cells):
        j = (3312+i)%512
        idx = t.band(j)
        charge = tariff(idx)[x]
        total+=charge
        penalty+=charge*cost_ratio(rows[j],idx,True,False)
    assert t.A*total<t.LIMIT
    conditional = TAIL+t.PASS*t.B*penalty/(t.LIMIT-t.A*total)
    print(name,"fixed prefix cost and conditional ppm",total,ceil(conditional*10**6))
    assert conditional<F(5,1000)
    for plan in (126,296,"blind",300):
        if plan==300 and name=="separate":
            continue
        retained = 0
        gains = []
        blind = plan=="blind"
        for i,x in enumerate(cells):
            j=(3312+i)%512
            if blind and 2320<=i<2352:
                assert j<32
                gains.append(0)
                continue
            idx=kind(j,plan)
            r = (171*j)%512
            excess = max(F(0),cost_ratio(rows[j],idx,min(diff[r][1:])>=500,blind)-1)
            actual = tariff(idx)[x]
            bill = actual+ceil(excess*actual)
            covered = moments(idx)[0]+ceil(excess*tariff(idx)[t.CAP])
            retained+=bill
            gains.append(bill-covered)
        if plan==126:
            for b,count in t.sets(126).items():
                choices=[sum(gains[i:i+8]) for i in range(80*b,80*b+80,8)]
                retained-=sum(sorted(choices)[:count])
        elif plan==296:
            retained-=sum(gains[:2320])+sum(gains[2352:])
        else:
            retained-=sum(gains)
        print(name,plan,"prefix cost and excess",retained,retained-baseline(plan))
        assert retained<=(506 if blind else 400)*UNIT


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for n in ("separate","two","repeat","constant","alternating","field"):
        evaluate(n)
