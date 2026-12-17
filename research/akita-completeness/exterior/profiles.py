from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from math import ceil
from pathlib import Path
import json

from cost import CORE, HERE, SCALE, TABLE, WIDE, columns, kind, residual
from report import CASES, energy, profile, verify_layout

def scatter_tail(n):
    entries = [tuple(map(int,row.split())) for row in Path(f"scatter{n}.root").read_text().splitlines()]
    live = {b for b,_,_ in entries}
    assert len(entries)==56 and len(live)==n and all(abs(x)==1 for _,_,x in entries)
    counts = Counter(k for _,k,_ in entries)
    unique = {b for b,k,_ in entries if k>=640 and counts[k]==1}
    if live==unique:
        return True
    assert any(not any(i==b and k>=640 for i,k,_ in entries) for b in live)
    return False

def evaluate(plan,values):
    selected = {10*b+a for b in plan.blocks for a in range(10)}
    assert len(values)==6144 and not any(values[5904:])
    assert max(values[5712:5904])<=224
    upper = values.copy()
    upper[5712:5904] = [224]*192
    pairs = profile(upper,selected)
    counts = Counter(j for b in plan.blocks for j in columns(b))
    assert all(n==counts[j] for j,(n,c) in enumerate(pairs))
    return sum(residual(plan,kind(j),n,c) for j,(n,c) in enumerate(pairs))

def price(e):
    return TABLE[min(len(TABLE)-1,bisect_left(TABLE,(e,)))][1]

def ppm(score):
    return ceil(F(score*10**6,SCALE))

def run():
    verify_layout()
    assert scatter_tail(6) and not scatter_tail(56)
    wide = {"scatter6","constant","alternating","field"}
    hashes = json.loads((HERE.parent/"reference/profiles.json").read_text())
    print("case\tmax_energy\tover_46000\traw_ppm\tresidual90_ppm\tresidual240_ppm")
    for name in CASES:
        sha,v = energy(name)
        assert hashes[name]["sha256"]==sha
        energies = [sum(v[j::512]) for j in range(512)]
        score = sum(price(e) for e in energies)
        result = []
        for plan in (CORE,WIDE):
            if plan is WIDE and name not in wide:
                result.append("-")
                continue
            charge = evaluate(plan,v)
            result.append(ppm(charge))
            assert charge*1000<=plan.budget*SCALE, (name,plan.name,ppm(charge))
        print(name,max(energies),sum(e>46000 for e in energies),ppm(score),*result,sep="\t")

if __name__=="__main__":
    run()
