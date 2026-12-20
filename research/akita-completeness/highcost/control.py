from bisect import bisect_left
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial

import combined as co
import sharper as sh
from geometry import source

from high import (
    DENSITY,
    FIX,
    ORDERS,
    SELECT,
    SIGMA,
    WALLEND,
    C,
    M,
    P,
    charge,
    moments,
    wall,
)


def mult(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def mean_cumulants():
    top = max(ORDERS) // 2
    fitted = [[]]
    polynomials = []
    for k in range(top + 1):
        moments_k = [
            factorial(2 * k) * comb(2 * k, j) // factorial(j) for j in range(2 * k + 1)
        ]
        polynomials.append(moments_k)
        if not k:
            continue
        c = moments_k.copy()
        for j in range(1, k):
            t = mult(fitted[j], polynomials[k - j])
            c = [a - comb(k - 1, j - 1) * b for a, b in zip(c, t, strict=True)]
        assert min(c) >= 0
        fitted.append(c)
    v = F(56, 2 * SIGMA)
    weighted = [0] + [
        63 * p[0] + sum(x * v**j for j, x in enumerate(p)) for p in fitted[1:]
    ]
    m = [1]
    for k in range(1, top + 1):
        m.append(
            sum(comb(k - 1, j - 1) * weighted[j] * m[k - j] for j in range(1, k + 1))
        )
    square = [
        F(sum(j ** (2 * k) for j in range(-8, 8)), 16) for k in range(2 * top + 1)
    ]
    both = [F(1)] + [F(0)] * (2 * top)
    for w in (1,) * 32 + (2,) * 96:
        both = [
            sum(comb(k, i) * w**i * square[i] * both[k - i] for i in range(k + 1))
            for k in range(2 * top + 1)
        ]
    for s, r, u, h in moments():
        assert r == DENSITY * m[s // 2] * (16 * SIGMA) ** s
        assert u == DENSITY * both[s]
        assert h == SELECT * F(factorial(2 * s), 2**s * factorial(s))
    print(
        "independent spectral cumulant and site-power controls",
        top,
        max(ORDERS),
        flush=True,
    )


def layout(rows):
    slots = {(0, c) for c in range(6)}
    for r in rows:
        for j in range(11):
            slots.add(divmod(16768 + 11 * r + j, 256))
            slots.add(divmod(15360 + (11 * r + j) // 8, 256))
    slots.update((109, c) for c in range(128, 195))
    markers = ["z"] * (60 * 512)
    for r, c in slots:
        for kind in range(3):
            for m in range(16):
                markers[48 * c + 16 * kind + m] = "h" if kind == 2 else "f"
        for k in range(32):
            markers[12288 + 32 * r + k] = "f"
        for k in range(128):
            markers[15808 + 128 * r + k] = "t"
    markers[29696:] = ["f"] * 1024
    group = [Counter(markers[j::512]) for j in range(512)]
    sizes = [(g["f"], g["h"], g["t"]) for g in group]
    assert sizes == source(rows, {0})
    assert max(Counter(c for r, c in slots).values()) <= 12
    assert all(x <= 11 and y <= 5 and z <= 6 for x, y, z in sizes)
    covered = set()
    for r in rows:
        for q in {divmod(16768 + 11 * r + j, 256)[0] for j in range(11)}:
            if q < 109:
                covered.update((15808 + 128 * q + z) % 1024 for z in range(128))
    assert len(covered) == 1024
    print(
        "sparse forward layout, roots, protected L2 channels",
        len(rows),
        len(covered),
        flush=True,
    )


def walls(i, limit=WALLEND):
    m = M[i]
    price = [m * (p - 1) for p in P[i]]
    baseline = 19264 + FIX[i] + m - 1
    result = [(0, 1)] * (limit + 1)
    step = 0
    for l, c in enumerate(C):
        x = 50 * l - 49 - baseline
        start = max(0, -((limit - x) // m))
        end = bisect_left(price, (5 * c + 2) // 3)
        for j in range(start, end):
            k = x - m * j
            assert 0 < k <= limit
            a, b = result[k]
            v = price[j]
            n = 5 * c - 3 * v
            if n * b > a * v:
                result[k] = (n, v)
            step += 1
    a, b = 0, 1
    for k, (c, d) in enumerate(wall(i, limit)):
        u, v = result[k]
        if b * u > a * v:
            a, b = u, v
        assert d * a == c * b * 5
    print(
        "independent reverse-price scan, band, positive transitions",
        i,
        step,
        flush=True,
    )


def test_prices():
    full = (25, 8, 28, 110)
    sparse = (11, 5, 6, 12)
    lines = {
        (full, 0, 6): 10036,
        (full, 0, 8): 419,
        (full, 100, 8): 2819,
        (full, 200, 8): 19923,
        (sparse, 1400, 1): 1,
    }
    for (profile, d, t), target in lines.items():
        assert charge(d, F(t, 10), *profile) == target
    joint = {
        (full, 0, 8, 0, True): 440,
        (full, 100, 8, 0, True): 2977,
        (sparse, 0, 8, 26000, False): 1,
        (sparse, 50, 8, 26000, False): 30,
        (sparse, -100, 9, 26000, True): 25,
        (sparse, 0, 10, 26000, True): 1,
    }
    for (profile, d, t, b, r), target in joint.items():
        assert co.joint_fee(profile, d, F(t, 10), b, r) == target
    sharper = {(0, 8): 7, (50, 8): 46, (150, 9): 67}
    for (d, t), target in sharper.items():
        assert sh.joint(sparse, d, F(t, 10)) == target
    print("table rows matched", len(lines) + len(joint) + len(sharper), flush=True)


def main():
    mean_cumulants()
    layout([11, 58, 104, 151])
    layout([11, 58, 104, 151, 197, 244, 337, 663])
    for i in range(4):
        walls(i)
    test_prices()


if __name__ == "__main__":
    main()
