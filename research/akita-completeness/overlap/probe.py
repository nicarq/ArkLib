from pathlib import Path
import csv
import sys
from fractions import Fraction as F

from budget_check import (ROOT, BASE, SIZES, IMAGE, LOW, LIMIT, IMAGE_CURVE, LINEAR,
                          CUTOFF, LOW_LIMIT, LOW_FEE, LOW_CURVE, fee)
from histories_check import (CASES, EXTRA, FULL, check_t1, support, counts, check_openings,
                             offered, energy, readout)
from moments import segments
from cost import kind
import marginals


def indices(name, root):
    valid = offered(name, root, FULL)
    chosen = set()
    for b, n in SIZES.items():
        first = sorted(u for u in valid if u//10 == b)[:n]
        assert len(first) == n
        chosen.update(first)
    assert len(chosen) == 126
    return chosen


def score(v):
    return sum((5 if j < 240 else 2)*max(0, sum(v[j::512])-BASE[kind(j)])**2
               for j in range(512))


def check(v, nrows, chosen, charges):
    work = v.copy()
    work[3072:3312] = charges
    work[5712:5904] = [224]*192
    low_cost = 0
    for label, group in segments():
        if nrows[label] < 2:
            continue
        for i in group:
            d = work[3*i]-LOW
            t = kind((3*i)%512)
            a, b = LINEAR[t], LOW_CURVE[t]
            assert d <= LOW_LIMIT
            low_cost += max(0, d)*(a+b*max(d, 0))
            work[3*i] = LOW
    assert low_cost <= LOW_FEE
    initial = score(work)
    capped = work.copy()
    fixed = work.copy()
    excess = [0]*512
    for b, n in SIZES.items():
        charge = 0
        w = min(n, sum((414+10*b+a)%64 < 10 for a in range(10)))
        for u in chosen:
            if u//10 != b:
                continue
            for i in range(3312+8*u, 3320+8*u):
                t = kind(i%512)
                z = max(0, work[i]-IMAGE)
                assert z <= CUTOFF
                excess[i%512] += z
                capped[i] -= z
                fixed[i] = IMAGE
                charge += z*(LINEAR[t]+IMAGE_CURVE[t]*z)
        assert charge <= fee(n, w)
    residual = score(capped)
    all_images = score(fixed)
    assert all(x <= y and x <= z for x, y, z in zip(capped, work, fixed))
    assert residual <= min(initial, all_images)
    assert sum(x*x for x in excess) <= 2133000000
    response = work.copy()
    response[3312:5712] = [IMAGE]*2400
    pure = score(response)
    assert pure <= marginals.LIMIT
    rows = list(marginals.parts())
    denominator = sum(F(1, r) for _, _, _, _, r, _ in rows)
    losses = [F(0), F(0)]
    totals = [0, 0]
    for b, known, n, w, r, cap in rows:
        cells = [i for i in range(3312+80*b, 3392+80*b) if ((i-3312)//8 in chosen) == known]
        assert len(cells) == 8*n and sum(kind(i%512) for i in cells) <= 8*w
        peak = bill = 0
        for i in cells:
            z = max(0, work[i]-IMAGE)
            peak = max(peak, z)
            bill += marginals.excess_cost(z, kind(i%512))
        losses[int(known)] += marginals.local_loss(peak, bill, cap, r, denominator)
        totals[int(known)] += bill
    return initial, all_images, residual, max(excess), low_cost, pure, *totals, *losses


def replay():
    sys.path.insert(0, str(ROOT/"digits"))
    with (ROOT/"shifts/hashes.tsv").open() as f:
        expected = {r["case"]: r for r in csv.DictReader(f, delimiter="\t")}
    assert len(expected) == len(CASES)+len(EXTRA) == 13
    print("case\tno_images\tmean126\tmin126\tmax_overlap\tlow_positive"
          "\tresponse\tbill174\tbill126\tloss174\tloss126")
    for name in (*CASES, *EXTRA):
        root = support(name)
        _, live, regular = check_t1(name, root)
        chosen = indices(name, root)
        witness, v = energy(name)
        charges, _, _, source, basis = readout(name)
        check_openings(name, live, charges)
        assert [witness, source, basis] == [expected[name][k] for k in ("witness", "source", "opening_basis")]
        values = check(v, counts(regular), chosen, charges)
        assert values[0] <= LIMIT and values[2] <= LIMIT
        print(name, *values, sep="\t", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    replay()
