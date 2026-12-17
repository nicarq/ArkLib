from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import accumulate
from math import isqrt
import re

from budget_check import (BASE, BETA, CUTOFF, HERE, IMAGE, IMAGE_CURVE, LIMIT, LINEAR,
                          LOW_CURVE, LOW_LIMIT, MASS, STEPS, TILT, UNIT, dual, fee, square_cdf)
from lanes import ORDER, lane, packed
import marginals
from partitions import RATES


def extend(weights, support):
    result = Counter()
    for x, mass in weights.items():
        for y in support:
            result[x+y] += mass
    return result


def check_lanes():
    samples = [[x*x-22+x%2 for x in range(-8, 8) if x%4 == r] for r in range(4)]
    seen = 0
    for a in range(17):
        for b in range(17-a):
            for c in range(17-a-b):
                hist = (a, b, c, 16-a-b-c)
                counts = Counter()
                for bit in [0, 2]:
                    law = Counter({0: 1})
                    for r, n in enumerate(hist):
                        for _ in range(n):
                            law = extend(law, samples[(r+bit)%4])
                    counts.update(law)
                direct = [sum(v*x**k for x, v in counts.items()) for k in range(ORDER+1)]
                assert direct == [w*2*4**16 for w in lane(*hist)]
                seen += 1
    assert seen == 969
    assert packed()[0][2] == 26*(16*416+32**2)
    assert packed()[1] == 26*16*336
    print("969 independent lane histograms matched through order 38")


def check_images():
    counts = Counter({0: 1})
    for i in range(128):
        counts = extend(counts, [(2 if i%4 else 1)*x*x for x in range(-8, 8)])
    assert list(accumulate(counts[x] for x in range(14337))) == square_cdf(1)
    assert sum(counts.values()) == MASS
    with localcontext() as ctx:
        ctx.prec = 60
        checks = [(*key, r, 29, fee(*key)) for key, r in TILT.items()]
        checks.extend((*key, r, marginals.POWER, marginals.tilted_fee(*key, r, marginals.POWER))
                      for key, r in RATES.items())
        for n, w, r, exponent, cap in checks:
            theta = Decimal(r)/(2*UNIT)
            log_moments = []
            for a, c in zip(LINEAR, IMAGE_CURVE):
                moment = sum(k*(theta*(a+c*(x-IMAGE))*(x-IMAGE)).exp() if x > IMAGE else k
                             for x, k in counts.items() if x <= IMAGE+CUTOFF)
                log_moments.append((moment/MASS).ln())
            for width in range(w+1):
                log_p = 8*((n-width)*log_moments[0]+width*log_moments[1])-theta*cap
                assert log_p < -exponent*Decimal(2).ln()
    print("14,337 packed masses and all tilt widths matched")


def prices(slots, beta, bound, fees):
    count = 0
    for t, limit in enumerate(fees):
        a, b, u = LINEAR[t], LOW_CURVE[t], IMAGE_CURVE[t]
        last = BASE[t]+2*LOW_LIMIT+slots*CUTOFF
        peak = isqrt(bound//5)+9520
        last += peak if t else max(peak, isqrt(bound//2))
        for e, price in STEPS:
            start = max(0, e-49)
            if start > last:
                break
            _, l, s, v = dual(t, start-BASE[t], slots, beta)
            assert 0 <= s <= l and 0 <= v <= l
            debt = F(l*l, 4*beta)+F((s-a)**2, 2*b)+F(slots*(v-a)**2, 4*u)
            debt += 2*LOW_LIMIT*(l-s)+slots*CUTOFF*(l-v)
            floor = limit-debt
            for x in range(start, min(e, last)+1):
                assert price <= floor+l*(x-BASE[t])
                count += 1
    return count


def stress():
    for z in (0, 1, 300, 1024, 2799, 2800):
        for row in ([z]*4, [0, 0, 0, z], [z, 0, CUTOFF, 0]):
            bill = sum(x*(44000+167*x) for x in row)
            assert 4*bill >= 4*44000*sum(row)+167*sum(row)**2
            if all(x == z for x in row):
                assert 4*bill == 4*44000*sum(row)+167*sum(row)**2
    assert 2*38729**2 <= LIMIT < 2*38730**2
    assert 5*24494**2 <= LIMIT < 5*24495**2
    old = [tuple(map(int, x.split())) for x in (HERE.parent/"columns/table.txt").read_text().splitlines()]
    assert dict(old)[100000] == 512*UNIT and dict(STEPS)[100000] < 101*UNIT
    print("Equality at perfect overlap, residual boundaries and the old saturation checked")


def audit():
    src = (HERE/"Prices.lean").read_text()
    assert not re.search(r"\b(sorry|admit|axiom)\b", src)
    names = set(re.findall(r"^theorem (\w+)", src, re.M))
    assert len(names) == 16
    for line in (HERE/"axioms.log").read_text().splitlines():
        name, axioms = re.fullmatch(r"'AkitaOverlap\.(\w+)' depends on axioms: \[(.*)\]", line).groups()
        names.remove(name)
        assert set(axioms.split(", ")) <= {"propext", "Quot.sound", "Classical.choice"}
    assert not names
    print("Sixteen Lean lemmas use only standard axioms")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    audit()
    check_lanes()
    check_images()
    assert prices(4, BETA, LIMIT, (277703680, 721530448)) == 101830+101615
    assert prices(5, marginals.BETA, marginals.LIMIT, (272021661, 689144107)) == 85421+89921
    print("203,445 four-slot and 175,342 five-slot integer prices verified")
    stress()
