"""Expose boundary images and bound one nonnegative eighth power on the ten block-14 outputs."""
from fractions import Fraction as F
from math import ceil, comb

from layout import comparison, layout, product_bound, q, Q
from trial_score import SLOPES, lanes
from mixture import prior


def interior(row):
    lo = row*256-16768
    return {j for j in range(710) if lo <= 11*j and 11*(j+1) <= lo+256}


def score_moment():
    moments = [F(1)]+[F(0)]*8
    assert lanes(14) == [3]*10 and SLOPES[3] == 3
    for w, count in ((3, 80*32), (6, 80*96)):
        atom = [sum((w*(d*d-F(43, 2)))**k for d in range(-8, 8))/16 for k in range(9)]
        assert atom[1] == 0
        for _ in range(count):
            moments = [sum(comb(k, j)*atom[j]*moments[k-j] for j in range(k+1))
                       for k in range(9)]
    assert moments[2] == 3**2*80*416*1513//4
    return moments[8]


def report():
    product_bound()
    total = F(0)
    corrections = []
    for r in range(66, 96):
        words = interior(r)
        assert len(words) in (22, 23)
        for k, terms in enumerate(layout(r, True)):
            reconstructed = {}
            for j in words:
                for c in range(8):
                    for d in range(9):
                        h, m = divmod(11*c+d, 8)
                        if m == k:
                            key = 16768+11*j+h-r*256
                            assert key not in reconstructed
                            reconstructed[key] = 96 if d < 7 else (93 if d == 7 else 71)
            assert terms == reconstructed
            correction, _ = comparison(terms, k == 7)
            corrections.append(correction)
            total += 16*(F(110, Q)+correction)
    assert len(corrections) == 240 and max(corrections)*2**130 < 1
    assert total*2**109 < 1
    print("rows 66 through 95, 240 checks, correction below 2^-130, total below 2^-109")
    for last, active in ((92, 640), (95, 710)):
        chosen = set().union(*(interior(r) for r in range(66, last+1)))
        exposed = set(range(active))-chosen
        assert len(exposed) < 2*(last-65)
        print("rows", last-65, "interior images", len(chosen), "exposed", len(exposed))
    for m in range(1, 31):
        assert 10*q**128*16**(2048*(2*m-1))*2**4091 < q**(512*m)
    moment = score_moment()
    norm = (3*80*224*1200)**8
    maximum = (3*80*224*43)**8
    field = F(q, q-99*1280)
    charge = field*moment+maximum*F(1, 2**4091)+(norm+maximum)*total
    print("grid eighth moment", moment)
    print("raw eighth moment upper", ceil(charge))
    print("extra score ppb, reached joint upper ppb")
    for d in (50000, 75000, 100000, 125000, 150000, 175000, 200000):
        print(d, ceil(10**9*prior.START*charge/d**8))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
