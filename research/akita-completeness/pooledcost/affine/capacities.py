from collections import Counter
from fractions import Fraction as F
from functools import cache
from math import ceil

from wraps import constants

L = {0: 0, 4: 560, 8: 967, 16: 1476, 24: 1780, 32: 1990, 40: 2149, 48: 2280}


@cache
def loss(n):
    if n in L:
        return F(L[n], 1000)
    a = max(t for t in L if t < n)
    b = min(t for t in L if t > n)
    return (L[a] * (b - n) + L[b] * (n - a)) * F(1, 1000 * (b - a))


@cache
def need(n, b):
    if 2 * b > 100 * n:
        return 1000000
    return ceil(F(4000 * b + 1, 1000) / loss(n))


@cache
def layout(block):
    first = (64 * block + 2) // 3
    J = 64 * (block + 1) // 3 - first
    slots = set(range(first, first + J))
    cells = set(range(64 * block // 3, (64 * block + 63) // 3 + 1))
    labels = {}
    groups = Counter()
    covered = Counter()
    for i in range(1024):
        start = 16768 + 11 * i
        for k in range(8):
            positions = [start + (k * 11 + t) // 8 for t in range(11)]
            rows = {j // 256 for j in positions if j % 256 in cells}
            assert len(rows) <= 1
            if rows:
                row = rows.pop()
                assert labels.setdefault(i, row) == row
                groups[row] += int(all(j % 256 in slots for j in positions))
                for t, j in enumerate(positions):
                    if j % 256 in slots:
                        covered[row, j % 256, (k * 11 + t) % 8] += 1
    assert len(labels) == 128 and len(groups) == 44
    assert covered == Counter(
        (r, j, t) for r in groups for j in slots for t in range(8)
    )
    assert sum(groups.values()) == 32 * J - 40
    assert set(groups.values()) in ({13, 14}, {14, 15})
    a, d = {6: (256, 2047), 7: (32, 255), 8: (304, 638), 9: (528, 638)}.get(
        block, (0, 0)
    )
    return (J, tuple(groups.values()), a, d)


def margin(block, delta, single, b, index=1):
    J, h, a, d = layout(block)
    z = 32768 // index
    if single:
        g = 128 * J - min(1024 + 8 * delta, z // 16) - a
        kappa = 20
    else:
        g = 256 * J - min(2112 + 16 * delta, (z + 512) // 8) - a
        kappa = 32
    return budget(g, kappa, h, d, delta, b)


def budget(g, kappa, h, d, delta, b):
    caps = [max(0, (g - kappa * min(h) - need(n, b)) // 10 + 1) for n in range(1, 45)]
    extra = sum(ceil(F(kappa * (v - min(h)), 10)) for v in h)
    gains = sorted(
        (min(128, max(0, m - 128 * j)) for m in caps for j in range(5)), reverse=True
    )
    w = gains[8 * delta]
    prices = [min(w * k + max(0, m - 128 * k) for k in range(6)) for m in caps]
    assert max(caps) <= 5 * 128
    room = sum(prices) - 8 * delta * w - d - extra
    assert room == sum(caps) - sum(gains[: 8 * delta]) - d - extra
    return (room, g, w, sum(prices), extra)


def bits(block, delta, single, index=1, test=margin):
    lo, hi = (0, 201)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if test(block, delta, single, mid, index)[0] > 0:
            lo = mid
        else:
            hi = mid
    return lo


def main():
    cs = constants()
    assert len(cs) == len(L)
    for c, v in zip(cs, L.values()):
        assert c**1000 * 2**v <= 1
    print("layout, exponents truncated at 200, per deficit 0 through 8")
    for block in range(12):
        J, h, a, d = layout(block)
        print("block", block, J, sorted(Counter(h).items()), a, d)
        for single in (False, True):
            print(
                "single" if single else "both",
                [bits(block, t, single) for t in range(9)],
            )
    print("block 6 by decreasing z")
    for delta in range(4, 9):
        for single in (False, True):
            print(
                delta,
                "single" if single else "both",
                [bits(6, delta, single, j) for j in range(1, 11)],
            )
    print(
        "block, deficit, first target, bits, margin, g, weight, sum of prices, correction"
    )
    for b in range(12):
        for t in range(9):
            goal = 143
            index = 1
            if b == 6 and t == 7:
                goal = 85
            if b == 6 and t == 8:
                index = 3
            data = margin(b, t, False, goal, index)
            if b == 6 and t >= 5 or t == 8:
                print(b, t, index, goal, *data)
            assert data[0] > 0
    for delta in (7, 8):
        for index in (1, 2, 3):
            print(
                "special",
                delta,
                index,
                *[margin(6, delta, False, b, index)[0] for b in (85, 143)],
            )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions to check the certificate")
    main()
