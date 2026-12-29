import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / s) for s in ("l3", "universal")
)

import actualprice as a
import onebody as o
from onebody import P, alpha, m
from primarychoice import check as choices
from primarychoice import exclusion, merged

assert __debug__


def prices(i, h, j, t, t0, g, n, *args, **kwargs):
    assert i == 8 and g == n == 0 and alpha == F(".99")
    p = min(1 - t * (1 + m.fixed(t0)[0]) / m.theta, alpha * t * F("1.16"))
    assert F(9 * j, 10000) <= p <= F(".11")
    return o.prices(i, h, j, t, t0, g, n, *args, **kwargs)


def high_energy():
    mu = F(".176")
    assert m.rp.profiles[1][0] == mu
    assert 528 + mu * 542 <= 625
    assert mu**2 * 542**2 * F(224, 64) <= (710 - 528) ** 2
    d = mu / 64
    gain = (
        (1 - mu) * 26500000
        - (1 - d / 4) * 25033103
        + (mu - d / 4) * 96 * 115248
        + mu * 496 * 224 * F("85.5")
    )
    assert gain > 431624
    return F(431624)


def evaluate():
    out = (
        m.review()
        + sum(F(1, 2**b) for b in (149, 175, 162, 280))
        + exclusion()
        + F(56, 2**160)
    )
    state = a.central, m.public, m.prices, a.prices, o.sharpen
    m.base.cache_clear()
    o.public.cache_clear()
    o.delta.cache_clear()
    steps = set()
    old = set()
    totals = []
    savings = high_energy()
    original = m.central, m.negative, m.aux
    high = []

    def record(fn):
        def tagged(i, h, r, j0, j, *args):
            amount = fn(i, h, r, j0, j, *args)
            if r == 1:
                high.append((amount, j))
            return amount

        return tagged

    try:
        m.central, m.negative, m.aux = map(record, original)
        a.central = (((95, 0, 0, 17), *a.central[0][1:]), a.central[1])
        m.public = o.public
        a.prices = prices
        o.sharpen = merged
        with o.settings():
            P.rate = 35
            for r in range(2):
                totals.append(sum(a.scheduled(r, 8, h, steps, old) for h in range(2)))
                print("Profile", r, m.logv(totals[-1]), flush=True)
    finally:
        m.central, m.negative, m.aux = original
        a.central, m.public, m.prices, a.prices, o.sharpen = state
        m.base.cache_clear()
        o.public.cache_clear()
        o.delta.cache_clear()
    assert sum(v for v, _ in high) == totals[1]
    extra = sum(v * P.upper(-F(9 * j, 10**7) * savings) for v, j in high)
    print("High energy", m.logv(extra))
    count = len(steps) + sum(r == 1 for r, *_ in steps)
    print("Pricing and detector counts", count, len(old))
    assert max(count, len(old)) <= 256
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
    choices()
    evaluate()
