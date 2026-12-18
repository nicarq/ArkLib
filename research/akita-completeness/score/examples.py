from math import ceil
from pathlib import Path

from cubic import ROOT, bounds, digest, opening_inputs, read
from policies import evaluate
from tariff import A, B, BANDS, CAP, LIMIT, PASS, V, F, band, moments, position, sets, tariff


def score(images,n):
    values = [tariff(position(i))[x] for i,x in enumerate(images)]
    if n==0:
        return sum(values)
    savings = [x-moments(position(i))[0] for i,x in enumerate(values)]
    total = 0
    for b,r in sets(n).items():
        rows = [sum(savings[i:i+8]) for i in range(b*80,b*80+80,8)]
        if n==296:
            total+=sum(rows[10-r:])
        else:
            total+=sum(sorted(rows)[:r])
    return sum(values)-total


def earlier(name,images):
    opener = opening_inputs(name,Path(name+".source").read_bytes(),{"opening_basis":digest(name+".basis")})
    base = [sum(images[(j-3312)%512::512])+224*(80<=j<272) for j in range(512)]
    rows,trace,par,mid,harm = [read(name+s) for s in (".bounds",".trace",".par",".mid",".harm")]
    fixed,penalty,ppm,_,_ = evaluate((rows,base,opener),trace,par,mid,harm)
    print(name,"previous harmonic policy, fixed, penalty and conditional ppm",fixed,penalty,ppm)
    return ppm


def inspect(name):
    for ext in ("source","basis","images","bounds","par","trace","harm","trip","mid"):
        print(name,ext,digest(name+"."+ext))
    images = list(map(int,Path(name+".images").read_text().splitlines()))
    assert len(images)==2400 and 0<=min(images)<=max(images)<=CAP
    previous = (ROOT/"response/history.log").read_text().splitlines()
    energy = [list(map(int,s.split()[-3:])) for s in previous if s.startswith("block 29 energy")]
    assert [sum(images[2352:]),sum(images[2320:2336]),sum(images[2336:2352])] == energy[("separate","two","repeat").index(name)]
    charges = list(bounds(name))
    assert len(charges)==512
    for t,(limit,w,_,_) in enumerate(BANDS):
        selected = [(u,v,h) for j,u,v,h in charges if band(j)==t]
        maxima = tuple(map(max,zip(*selected)))
        assert all(a<=b for a,b in zip(maxima,(limit,V,w)))
        print(name,"band, columns and joint maxima",t,len(selected),*maxima)
    actual,universal,spanning = (score(images,n) for n in (0,126,296))
    assert max(actual,universal,spanning)<=500*10**9 and spanning<=470*10**9
    assert LIMIT>A*actual
    conditional = PASS*B*actual/(LIMIT-A*actual)+F(199,200)**4096
    prior = earlier(name,images)
    assert conditional < F(prior-1,10**6)
    print(name,"maximum cell, actual, worst 126, fixed 296, conditional ppm",
          max(images),actual,universal,spanning,ceil(10**6*conditional))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for case in ("separate","two","repeat"):
        inspect(case)
