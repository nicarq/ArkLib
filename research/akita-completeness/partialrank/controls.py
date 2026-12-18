from collections import Counter
from itertools import product
from math import comb, ceil
from fractions import Fraction as F
import json
import runpy
from example import ROOT, DIAGONALS, LATE, BASIS, positions, rows


def projection():
    q = 5
    support = Counter((x,y,(x+y)%q) for x,y in product(range(q),repeat=2))
    for index in range(3):
        other = {tuple(z[j] % q for j in range(3) if j != index):z[index]%q for z in support}
        assert len(other) == q*q
    half = [(x, 2*x%q) for x in range(q)]
    assert all(len({z[i] for z in half}) == q for i in (0,1))
    assert all((a+2*b)%q == 0 for a,b in half)
    assert all((a+2*b)%q and (a-2*b)%q
               for a,b in product(range(q),repeat=2) if (a == 0) != (b == 0))
    print("two marginally uniform halves on a single CRT factor, full rank fails")


def native():
    for depth in range(1,5):
        width = 4*8**depth
        counts = Counter()
        top = Counter()
        for n in range(-width//2,width//2):
            low, x = [], n
            for _ in range(depth):
                d = (x+4)%8-4
                low.append(d)
                x = (x-d)//8
            assert -4 <= x < 4
            counts[tuple(low)] += 1
            top[tuple(low),x] += 1
        assert set(counts.values()) == {4} and set(top.values()) == {1}
        assert len({t for _,t in top}) < 8
    seen = {}
    for i, g, u in product(range(1024),range(8),range(11)):
        r, j = divmod(16768+(88*i+11*g+u)//8, 256)
        if 66 <= r <= 108 and j >= 16:
            assert seen.setdefault(i,r) == r
    assert any((16768+11*i)//256 != (16778+11*i)//256 for i in range(1024))
    print("four top completions on each smaller grid, disjointness verified from raw positions")


def anchor_counts():
    total = 0
    for b in range(6,10):
        available = {i: Counter() for i in range(1024)}
        for address in range(4,63):
            j, plane = divmod(64*b+address, 3)
            if plane:
                continue
            for r in range(65,109):
                offset = 256*r+j-16768
                if offset >= 0:
                    available[offset//11][r] += 1
        for a in range(10):
            excluded = {u//88 for u in range((64*a+4)*8,(64*a+64)*8)}
            keys = {i for i,c in available.items() if max(c.values(), default=0) >= 9
                    and i%128 not in excluded}
            assert len(keys) >= 44
            assert len({i%128 for i in keys} & set(range(59,128))) <= 8
            total += 1
    assert sum(comb(41, i) for i in range(1,7)) == 5358577
    print("anchor counts recovered from low and middle addresses", total)


def variant():
    reps = positions()
    free = LATE - set.union(*reps)
    base = min(free)
    assert base in LATE
    columns = {}
    for row in rows("dependent"):
        assert row[0] == row[base] == 1
        for rep, j in zip(reps[:120], DIAGONALS, strict=True):
            if j < 1408:
                k, = rep & LATE
                assert row[j] == row[k]
                columns[j] = k
    assert len(columns) == 66
    shifts = range(1,1409)
    assert len({k%2048 for k in shifts}) == 1408 and max(shifts) < 2048
    assert BASIS+1 == 1003
    print("polynomial variant, scalar span deficit", len(shifts), "tail copies", len(columns))


def rounded():
    previous = runpy.run_path(str(ROOT/"shiftprice/controls.py"))["bound"](False,11)
    assert previous == 6804
    full = ceil((previous-131)*F(1053,1051)+147)
    halves = ceil((previous-131)*F(1057,1051)*F(2004922673,1934520417)
                  *F(50944000000000-72*511903766800,50944000000000-72*512338400688)+181)
    assert full == 6833 and halves < 7300
    print("rounded cross-check with early multiplicity three, full and halves, ppm", full, halves)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    projection()
    native()
    anchor_counts()
    variant()
    rounded()
    records = json.loads((ROOT/"partialrank/graph.json").read_text())
    assert len(records) == len({r["pdf_sha256"] for r in records}) == 8
    assert all(r["route"] == "matched_claim" and r["snapshot"] in r["page_url"] for r in records)
    assert len({r["snapshot"] for r in records}) == 1
    print("Graphify references on one snapshot", len(records))
