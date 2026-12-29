import sys
from fractions import Fraction as F
from functools import cache
from itertools import combinations_with_replacement, pairwise, permutations
from math import ceil
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / s) for s in ("l3", "universal")
)

from onebody import C, J, P
from signedlag import rarity
from spectrumcap import fields, scale
from tiltfield import rates

assert __debug__
rows = (6, 7, 8, 10, 11)
high = (*range(12), 14, 15, *range(23, 30))
masks = range(5)
a = F(".9")
b = F(".8")
unit = F(1, 10**6)
thresholds = (35, 40, 44)


def choices():
    def allowed(r, j):
        i = r * 512 + j - 3312
        return i // 80 in high and i % 80 >= 32

    states = {(0,) * 5}
    columns = set()
    for j in range(0, 512, 16):
        if j == 208:
            continue
        eligible = [i for i, r in enumerate(rows) if allowed(r, j)]
        for i in eligible:
            assert all(allowed(rows[i], j + w) for w in range(16))
        states = {
            tuple(n + (idx == i) for idx, n in enumerate(k))
            for k in states
            for i in eligible
        }
        columns.update(range(j, j + 16))
    states = {k for k in states if min(k) >= 3}
    for i, other in permutations(masks, 2):
        assert any(k[i] == 3 and k[other] <= 9 for k in states)
    assert len(columns) == 496
    while columns:
        current = {j for j in columns if (j + 240) % 512 not in columns}
        assert current
        columns -= current


def hashing():
    x = F(".28")
    term = max(2**11 * x**64, 2**21 * x**62)
    assert term * 2**92 < 1
    n = 3 * 256 * 5**31 * 2**5
    loss = n * (
        2 ** (4096 + (3780 + 129) * 5) * term**496
        + (1 + 2 ** (3780 + 129) * term**48) ** 5
        - 1
    )
    assert loss * 2 ** (128 + 280) < 1
    assert 1 + F(1, 2**128) < F(2**32, 2**32 - 99)


def clipping():
    assert C.Q == P.Q and all(P.m.maxj[d] == 3350 for d in range(1, 5))
    j = 95
    s = j * a * unit
    phi = s / 1024
    p = phi * F(271, 270) / b
    gap = F(".065") - 2 * p * 124 * 710
    assert gap > 0 and C.explow(gap**2 / (4 * p * 248)) > 2 * 496 * 128 * 1000 * C.Q
    assert (
        s / b < F(".000110")
        and C.bigexp(s / b * F(1025, 1024) * 224 * 256) < 2**11 * C.Q
    )
    assert J == 625
    bound = F(31, 2) * 224 * J
    cost = 224 * (5952 + 710 - 528) * 96
    y = 2 * phi / (1 - a)
    assert 1 + y * cost + F(C.bigexp(y * bound), C.Q) * (cost / bound) ** 2 < 2**20


@cache
def raw(j, k, w):
    assert 40 <= j <= 95
    bound = F(31, 2) * 224 * J
    phi = j * a * unit / 1024
    p = phi * F(271, 270)
    y = 2 * phi / (1 - w)
    c = k * (F(C.bigexp(y * bound), C.Q) - 1 - y * bound) * (1 - w) / bound**2
    v = p * F(85, 4) * 3234 / w
    assert 2 * v < 1
    return p / (1 - 2 * v) + c, p * (1 + v / (1 - 2 * v)) + c


@cache
def merged(j, k, n):
    assert n == 1 and k == P.m.maxj[7]
    return tuple(map(max, zip(raw(j, 855, a), raw(j, 3350, b), strict=True)))


def exclusion():
    x = P.upper(-35) + P.upper(-rarity[6])
    y = P.upper(-rarity[4])
    return 40 * 10 * (56 * x**3 + y**2)


def radial():
    top = fields(128, F(25, 4))[-1][-1]
    assert top * P.upper(F("-133.2")) < scale * 2**98
    assert min(p for p, z in rates()) >= F(".2325")
    assert all(z >= 0 for p, z in rates())
    assert 50 * F(".2325") >= F(31, 8)
    assert 50 * F(31, 8) - F(".2325") * 50**2 / 2 < 0


def saving(r):
    h = min((F("133.2") + r) / 50, F(31, 8))
    return r - h * h / F(".465")


def weights(j):
    assert rarity[5] < rarity[4] <= min(rarity[1:5])
    base = a * P.lg(F(P.m.low(j), C.Q))
    floor = a * P.charge(j, 35) / 512
    types = [(x, a * P.charge(j, y) / 512) for x, y in pairwise(thresholds)]
    for d in range(7, 0, -1):
        w = a if d >= 5 else b
        r = F(44) if d == 7 else rarity[d]
        cost = w * P.m.loglow(j * a / w, d) - base
        types.append((r, cost))
    return [(r, max(F(0), cost - floor)) for r, cost in types]


@cache
def penalties(j):
    levels = weights(j)
    thin = F(0)
    low = F(0)
    for n in (1, 2):
        for items in combinations_with_replacement(levels, n):
            if n == 2 and min(r for r, _ in items) >= rarity[4]:
                continue
            price = sorted((v for _, v in items), reverse=True)
            fee = 48 * price[0] + (144 * price[1] if n == 2 else 0)
            extra = sum(r - 7 for r, _ in items)
            rest = max(0, fee - extra / 100)
            power = F(9 * j, 10000)
            losses = rest / power - sum(saving(r) for r, _ in items)
            thin += 5**n * P.upper(-7 * n)
            low += 5**n * F(
                ceil(P.upper(F(ceil(losses * 10**6), 10**6)) * 10**12), 10**12
            )
    assert thin < F(".05") and low < F(".02"), (j, float(thin), float(low))
    return thin, low


def check():
    choices()
    hashing()
    clipping()
    radial()
    assert exclusion() * 2**134 < 1
    bills = [penalties(j) for j in range(40, 96)]
    print("Discard relative to 2^-134", float(exclusion() * 2**134))
    print("Maximum increases", *(float(max(x)) for x in zip(*bills, strict=True)))


if __name__ == "__main__":
    check()
