import sys
from fractions import Fraction as F
from functools import partial
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / s) for s in ("l3", "universal")
)

from unmarked import P, a, alpha, exclusion, high_energy, m, merged, o, prices

assert __debug__


def public(i, h, r, j, j0, x, y):
    ordinary = o.public(i, 0, r, j, j0, x, y)
    if not h:
        return ordinary
    t, t0, g, n, _, _, delta = ordinary
    assert h == 1 and j == 60 and y <= 20
    u, v, k, b, z, e, _ = o.public(i, 1, r, j, j, x, y)
    assert (t, g, n) == (u, k, b) and v <= t0
    correction = t * m.mass * (m.fixed(t0)[1] - m.fixed(v)[1])
    return t, t0, g, n, z, e + correction, delta


def evaluate():
    out = (
        m.review()
        + sum(F(1, 2**b) for b in (149, 175, 162, 280))
        + exclusion()
        + F(56, 2**160)
    )
    state = a.central, m.public, m.prices, a.prices, o.sharpen
    original = m.central, m.negative, m.aux
    steps, detectors = set(), set()
    totals, high = [], []
    savings = high_energy()

    def record(fn):
        def tagged(i, h, r, j0, j, x, y, *slopes):
            assert h == 0
            amount = fn(i, h, r, j0, j, x, y, *slopes)
            if j <= 60:
                amount *= 1 + P.upper(F("-30.91"))
            if r == 1:
                high.append((amount, j))
            if j <= 60:
                return amount
            assert y <= 20 and j0 >= 60
            steps.add((r, i, 1, 60))
            before = m.prices
            try:
                if r == 0 and x == 4:
                    assert fn is original[0] and y == F(19, 2)
                    slopes = 1, 0
                    m.prices = partial(prices, width=y - x, lam=0, c=F("1.7"), f=0)
                second = fn(i, 1, r, j0, 60, x, y, *slopes)
            finally:
                m.prices = before
            if r == 1:
                high.append((second, 60))
            return amount + second

        return tagged

    m.base.cache_clear()
    o.public.cache_clear()
    o.delta.cache_clear()
    try:
        m.central, m.negative, m.aux = map(record, original)
        a.central = (((95, 0, 0, 17), *a.central[0][1:]), a.central[1])
        m.public = public
        a.prices = prices
        o.sharpen = merged
        with o.settings():
            P.rate = 35
            for r in range(2):
                totals.append(a.scheduled(r, 8, 0, steps, detectors))
                print("Profile", r, m.logv(totals[-1]))
    finally:
        m.central, m.negative, m.aux = original
        a.central, m.public, m.prices, a.prices, o.sharpen = state
        m.base.cache_clear()
        o.public.cache_clear()
        o.delta.cache_clear()
    assert sum(v for v, _ in high) == totals[1]
    extra = sum(v * P.upper(-F(9 * j, 10**7) * savings) for v, j in high)
    count = len(steps) + sum(r == 1 for r, *_ in steps)
    print("Pricing and detector counts", count, len(detectors))
    assert max(count, len(detectors)) <= 256
    assert all(i == 8 and h == 0 and r < 2 for r, i, h, _ in detectors)
    charge = F(".001") + (1 - alpha) * F(".05") + F(".11") * F(".02")
    for value, goal, bits in (
        (totals[0], F("90.35"), 130),
        (totals[1], F("75.50"), 108),
    ):
        total = (value + extra) * P.upper(charge) + out
        print("Joint bound", float(total * P.upper(goal)), float(total * 2**bits))
        assert (
            isinstance(total, F) and total * P.upper(goal) < 1 and total * 2**bits < 1
        )


if __name__ == "__main__":
    evaluate()
