from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import chain
from math import comb, factorial, log2

import coupled as t

assert __debug__

PARTS = (
    ((0, 22),),
    ((22, 48),),
    ((48, 64),),
    ((64, 91),),
    ((91, 118),),
    ((123, 144),),
    ((118, 123), (152, 163)),
    ((144, 152), (163, 171)),
    ((171, 192),),
    ((192, 219),),
    ((219, 246),),
    ((246, 272),),
    ((272, 298),),
    ((298, 320),),
    ((320, 334), (406, 409)),
    ((334, 342), (379, 382), (409, 414)),
    ((342, 363),),
    ((363, 379), (382, 390)),
    ((390, 406),),
    ((414, 432),),
    ((432, 448),),
    ((448, 464),),
    ((470, 486),),
    ((464, 470), (486, 488), (496, 504)),
    ((488, 496), (504, 512)),
)
SHIFT = (0, 2400, 1600, 1400, 1280)
I_CAP = (0, 11000, 22000, 28300)


def regions():
    t2 = t.regions()
    for i in range(230, 290):
        if i % 10 >= 4:
            t2[(30 + i) % 64].append(i)
    assert sum(len(x) for x in t2.values()) == 118
    for z, chosen in t2.items():
        first = 160 + (z + 2) % 64
        assert first in chosen and all((3312 + 8 * i) % 512 == 8 * z for i in chosen)
        assert len({i % 10 for i in chosen}) == len(chosen) <= 3
        assert len(chosen) <= 2 or z >= 10
        if len(chosen) == 3:
            high = set(chosen) - {first}
            assert all(i % 10 >= 4 for i in high)
            assert sum(i >= 230 for i in high) == 1
    return t2


def cap():
    assert I_CAP[2] == 2 * I_CAP[1]
    s = Q(1016, 1000)

    def mgf(step):
        def one(w):
            return Q(
                t.rounded(sum(step ** (w * x * x) for x in range(-8, 8)) / 16), t.PRICE
            )

        return t.RHO**128 * one(1) ** 32 * one(2) ** 96

    assert mgf(s) * mgf(s**2) * 2**157 <= s ** I_CAP[3]
    assert mgf(Q(1038, 1000)) * 2**157 <= Q(1038, 1000) ** I_CAP[1]


def groups(d):
    all_cols = []
    for part in PARTS:
        p = tuple(chain.from_iterable(range(a, b) for a, b in part))
        assert any(all(a <= j < b for j in p) for a, b in t.t.COHORTS)
        cols = tuple(3 * j % 512 for j in p)
        all_cols.extend(cols)
        used = {i for j in cols for i in d[j // 8]}
        late = {i // 10 for i in used if i >= 230}
        early = Counter(i % 10 for i in used if 160 <= i < 230)
        opening = Counter(i % 10 for i in used if i < 160)
        assert len(late) <= 1
        assert max(early.values()) <= 2 - len(late)
        assert max(opening.values(), default=0) <= 1
        yield cols
    assert sorted(all_cols) == list(range(512))


@cache
def large(n, q):
    ans = Q(1)
    for sigma in (0, 1):
        vcap = max(
            t.B + t.CAP[1] + I_CAP[d - sigma] + (n - 2 - d) * t.A + SHIFT[1]
            for d in range(1, 4 - int(n == 10))
        )
        path = (
            t.ROOT.parent / "l3" / f"direct{n + 2}.txt"
            if sigma
            else t.ROOT / "single.txt"
        )
        rows = [tuple(map(int, x.split())) for x in path.read_text().splitlines()]
        for v, p in rows:
            y = Q(p, 10**9) / t.U[n - 9]
            if y < Q(23, 20):
                continue
            u = y * max(t.FLOOR, 1 - q * (y - 1) / (1 - q)) ** 3
            if u >= 2:
                continue
            excess = max(0, v - 49 - vcap)
            ans = min(ans, q * u**t.POWER * Q(t.LOW[3 * excess], t.EXP))
        assert rows[-1][1] == 512 * 10**9
    assert q * 2**t.POWER >= 1
    return ans


@cache
def lower(weights):
    delta = max(q for _, q in weights)
    f = Q(1)
    for k in range(1, 5):
        w = 1 - (4 - k) * delta
        h = delta / (w - delta)
        g = w * (1 - 3 * h / 20) ** (t.POWER * (k - 1))
        for n, q in weights:
            if k == 4:
                g = min(g, large(n, q))
                continue
            u = q / (w - q)
            for y in (Q(23, 20), 1 + (1 - t.FLOOR) / u):
                step = y * max(t.FLOOR, 1 - u * (y - 1)) ** (k - 1)
                g = min(g, q * step**t.POWER)
        f *= g
    return f


def totals(price=t.estimate, tangent=None):
    d = regions()
    prices = [t.price(n) for n in t.TYPES]
    vals = [Q(0)] * 5
    for cols in groups(d):
        den = sum(t.U[j < 80] for j in cols)
        weights = tuple(sorted({(9 + int(j < 80), t.U[j < 80] / den) for j in cols}))
        f = lower(weights)
        if tangent is not None:
            f *= tangent * Q(4992, 10) / den
        assert f > 0
        poly = Counter({(0, 0, 0): Q(1)})
        for j in cols:
            chosen = d[j // 8]
            o = sum(i < 160 for i in chosen)
            r = len(chosen) - o
            w = t.U[j < 80] * prices[j < 80] / den
            for (k, x, y), a in list(poly.items()):
                if k < 4:
                    poly[k + 1, x + o, y + r] += a * w
        for (k, x, y), a in poly.items():
            cost = price(k, (x, y, 0, 0)) if k else Q(1)
            vals[k] += (
                comb(4, k)
                * factorial(k)
                * a
                * t.FLOOR ** ((4 - k) * t.POWER)
                * cost
                / f
            )
    return vals


def check():
    cap()
    vals = totals()
    print([round(log2(x), 3) for x in vals], flush=True)
    loss = (
        t.caps()
        + Q(512, 2**157)
        + Q(49, 100000 * 2**136)
        + Q(1, 2**168)
        + Q(1, 2**1490)
        + Q(1, 2**147)
    )
    for h, claim in (((0, t.H, t.H, t.H, t.H), Q(15, 1000)), (SHIFT, Q(33, 100))):
        units = (loss + t.joint_cost(vals, h)) * 2**136
        print(h, float(units), flush=True)
        assert units < claim
    assert (loss + 250 * sum(vals)) * 2**136 < Q(65, 100)


if __name__ == "__main__":
    check()
