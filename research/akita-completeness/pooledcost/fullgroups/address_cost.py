from fractions import Fraction as F
from math import ceil, comb, floor

from gridtail import quote
from groups import CELLS, TARIFF, physical
from hinge import earlier, whole_density
from payments import omitted
from rowbounds import Q
from weighted_tail import TARGET, limit
from window_prices import MINIMUM, SCALE, SHARE, SLOTS, choice
from window_rank import CAPS, OBSERVATIONS, PROFILES

ORDINARY = 2047 + 9 * 511
NATIVE = 2048
BASE = (*SLOTS, 12, 13, *range(16, 29))


def both(d, c):
    return F(10 * Q**128 * 16 ** (c + d), Q**d)


def fixed(d, c):
    return both(d, c) + F(20 * Q**64 * 256 ** (c + d), Q**d)


def direct():
    assert NATIVE == 1024 * 2
    for b in range(23, 29):
        start = 8 * b - 124
        assert 64 * b - 988 == 8 * start + 4 and start + 8 <= 108
        label = next(
            i
            for i in range(1024)
            if max(66, start + 1)
            <= (16768 + 11 * i) // 256
            == (16778 + 11 * i) // 256
            < start + 8
        )
        print("product block, whole interior label", b, label)
    count = 10 * Q**128 * 16**2048 + 20 * Q**64 * 256**2048
    assert F(count**2, Q**2048) < F(1, 2**28000) and F(1, 2**257) + F(1, 2**28000) < F(
        1, 2**256
    )
    assert 2 * 32**2 < Q and 33**2 < Q
    assert 20 * Q**64 * F(33**2, Q) ** 1024 < F(1, 2**19000)
    positive = fixed(1024, NATIVE)
    silent = F(8**NATIVE, Q**2048)
    assert positive + silent < F(1, 2**6100)
    print("ten targets, response pair and product exponents", 28000, 6100)
    return 8 * F(1, 2**128) + 9 * F(1, 2**19000) + 6 * (positive + silent)


def split():
    d = 2048
    comparison = both(d, NATIVE + ORDINARY)
    assert comparison < F(1, 2**18000)
    assert fixed(3072, NATIVE + ORDINARY) < F(1, 2**2100)
    print("first readout, half and full exponents at 2048 and 3072", 18000, 2100)
    return comparison


def missing():
    assert 2 * 16**2 < Q
    row, slot = divmod(16768, 256)
    assert (row, slot) == (65, 128) and 64 <= row < 96
    assert 64 * 14 + 2 == 12 * 64 + 65 * 2
    assert all(((16 * j + i) // 256) < 8 for j in (15, 79) for i in range(16))
    small = F(2**32, Q) ** 256 * (F(comb(8, 3), 8**5) ** 8)
    price = small + F(2 * 16**16 * 12, Q**4)
    assert price < F(1, 2**59)
    print("missing component, shared raw mass exponent", 59)
    return price


def partners(b):
    c = physical(b)
    assert set(c) == {3}
    other = set()
    for a in range(10):
        t = 10 * b + a
        shared = set(range(t % 64, 300, 64)) - {t}
        assert len(shared) == 4 and not other & shared
        assert all(physical(u // 10)[u % 10] == c[0] for u in shared)
        assert all(u // 10 in BASE + tuple(OBSERVATIONS) for u in shared)
        assert sum(u // 10 in OBSERVATIONS for u in shared) == 1
        assert all(u // 10 != 6 for u in shared)
        assert all(2048 + OBSERVATIONS.get(u // 10, 0) <= 4861 for u in shared)
        other.update(shared)
    print(
        "block, class and possible partner blocks",
        b,
        c[0],
        sorted({u // 10 for u in other}),
    )
    return other


def group(kind, p):
    t, f = quote(kind, tuple(sorted(p)), SHARE)
    return t + earlier * whole_density * f / SHARE


def partner():
    costs = []
    for pos in range(2 + len(PROFILES)):
        costs.append(
            max(
                choice(3, c)[pos]
                for c, r in zip(CAPS, MINIMUM, strict=True)
                if r <= 4861
            )
        )
    return ceil(F(sum(costs), 1000))


def bound(n):
    a = SHARE
    assert a < TARGET
    total = 0
    for b in BASE:
        p = physical(b)
        price = group("whole", p)
        total += price
        print("whole block, contribution in billionths", b, ceil(price * SCALE))
    assert len(set(BASE)) == len(BASE) == 23
    assert ceil(total * SCALE) <= 72939685
    print("230 together in billionths", ceil(total * SCALE))
    total = F(ceil(total * SCALE), SCALE) + F(83961038 + 1, SCALE)
    rate = F(919375, SCALE)
    cap, *line = limit(rate, total)
    assert cap + total >= F(454184779, SCALE)
    assert cap >= F(297284, 10**6)
    print(
        "remaining thirty score cutoff in millionths, line", floor(cap * 10**6), *line
    )
    for b, kind in ((14, "whole"), (15, "half")):
        omitted_cost = omitted(3)
        extra = group(kind, (3,) * 9)
        known = group("whole", (3,))
        partner_cost = 6 * known + 2 * F(n, SCALE)
        total += extra + omitted_cost + partner_cost
        print(
            "nine retained, omission and partners",
            b,
            ceil(extra * SCALE),
            ceil(omitted_cost * SCALE),
            ceil(partner_cost * SCALE),
        )
        cap, *line = limit(rate, total)
        assert cap >= F(236146 if b == 14 else 172329, 10**6)
        print(
            "remaining count, cutoff in millionths, line",
            30 - 10 * (b - 13),
            floor(cap * 10**6),
            *line,
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    loss = direct() + split() + missing()
    assert min(CELLS) >= 4 and max(map(max, TARIFF)) < 200000
    assert earlier * loss * 1000 < SHARE / SCALE
    assert not partners(14) & partners(15)
    bound(partner())
