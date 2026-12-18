import csv
from math import ceil
from pathlib import Path

from cubic import ROOT, bounds, digest
from examples import score
from tariff import A, B, BANDS, CAP, F, LIMIT, PASS, UNIT, V, band, tariff


def add_cost(rows,images=None):
    count = used = extra = 0
    for j,u,v,w in rows:
        t = band(j)
        target,width,m,k = BANDS[t]
        count+=int(u>target or w>width or v>V)
        capacity = V*UNIT+k*width**4
        need = v*UNIT+k*(w+max(0,u-target))**4
        if need<=capacity:
            continue
        upper = m*tariff(t)[CAP]
        if images is not None:
            part = images[(j-3312)%512::512]
            assert len(part)==m
            upper = sum(tariff(t)[x] for x in part)
        extra+=ceil(F(upper*(need-capacity),capacity))
        used+=1
    return count,used,extra


def inspect(name,record,previous):
    for ext,label in [(".bin","witness"),(".source","source"),(".basis","opening_basis")]:
        assert digest(name+ext)==record[label]
    for ext,label in [(".trace","trace_sha256"),(".harm","harmonic_sha256")]:
        assert digest(name+ext)==previous[label]
    raw = memoryview(Path(name+".bin").read_bytes()).cast("b")
    assert len(raw)==12*512*128
    images = [sum(x*x for x in raw[128*i:128*(i+1)]) for i in range(3312,5712)]
    assert max(images)<=CAP
    data = list(bounds(name))
    assert len(data)==512
    misses,paid,extra = add_cost(data)
    actual = add_cost(data,images)[2]
    assert 0<paid<misses and 0<actual<=extra
    pre = score(images,126)+extra
    assert pre<480*UNIT
    total = score(images,0)+actual
    assert A*total<LIMIT
    ppm = ceil(10**6*(PASS*B*total/(LIMIT-A*total)+F(199,200)**4096))
    assert ppm<int(previous["selected_ppm"])
    print(name,"missed, charged, extra, actual extra, worst 126 plus extra, old and new ppm",
          misses,paid,extra,actual,pre,previous["selected_ppm"],ppm)
    print(name,"triple digest",digest(name+".trip"))


def records(path):
    with path.open() as f:
        return {r["case"]:r for r in csv.DictReader(f,delimiter="\t")}


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    inputs = records(ROOT/"shifts/hashes.tsv")
    prior = records(ROOT/"harmonics/results.tsv")
    for case in ("constant","alternating","field"):
        inspect(case,inputs[case],prior[case])
