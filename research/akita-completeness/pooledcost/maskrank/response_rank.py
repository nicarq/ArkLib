from fractions import Fraction as F
from functools import cache
from math import ceil

from hinge import earlier
from mask_atoms import CONFIG, LIMIT, ROWS, TAPS, prefixes, risk
from rowbounds import Q, upper_root

MAXIMUM = 9458
CAPS = (700, 2000, 3300, 4590, 5900, 7200, 7850, 9458)
TIER = (31, 30, 29, 28, 27, 26, 22, 23)
PRECISION = 10**12


def geometry():
    assert MAXIMUM == 2048 + 2047 + 9 * 511 + 2 * (255 + 127)
    skip = {64 * a + j for a in range(4) for j in range(12, 22)}
    table = {}
    for r in range(66, 66 + ROWS):
        label = next(
            i
            for i in range(1024)
            if 256 * r <= 16768 + 11 * i
            and 16778 + 11 * i < 256 * r + 256
            and set(
                range(16768 + 11 * i - 256 * r, 16779 + 11 * i - 256 * r)
            ).isdisjoint(skip)
        )
        table[r] = label
    print("complete labels for rows 66 through 107", *table.values())
    assert max(TAPS) < 32
    for j in range(11):
        print(
            "slot, word groups and layers",
            j,
            divmod(8 * j + 6, 11),
            divmod(8 * j + 7, 11),
        )
    for offset in range(16 * max(TAPS)):
        assert sum(((8 * j + 7 - offset // 256) % 11) == 10 for j in range(11)) == 1
    assert F(2**32, Q) ** 2048 * (1 + F(4, 8**6)) ** 512 < 2
    assert ((1 << 30) - 1) // 7 * 4 < 1 << 30
    assert 2**31 == 2 * 8**10
    assert all(4 * sum(8**i for i in range(j)) < 8**j for j in range(11))
    assert 2 * 84 < Q and max(TAPS) <= 31


def bounds(p, t):
    d = MAXIMUM - p
    k, s = (8, 6) if t < 26 else (9, 8)
    first = ceil(F(10 * (2048 - 16 * 22) - d, 11))
    safe = 2048 - 16 * t
    difference = ceil(F(k * safe - d, k))
    joint = ceil(F(s * (safe + first) - d, s + 1))
    assert 0 < difference <= 2047 and 0 < first < joint <= 4094
    assert 11 * (first - 1) + d < 10 * (2048 - 16 * 22)
    assert k * (difference - 1) + d < k * safe
    assert (s + 1) * (joint - first - 1) + d + first < s * safe
    return difference, joint


@cache
def price(t):
    k, s = (8, 6) if t < 26 else (9, 8)
    total = risk(t, k - 1, 2) + risk(t, s - 1, 1) + F(1, 2**70)
    return upper_root(total, 2, PRECISION)


def layout():
    assert Q**1000 > 2**31999 and 31**1000 < 2**4955
    assert CAPS[-1] == MAXIMUM
    start = 0
    print("local width, taps, minimum list margin in millibits and bias in trillionths")
    for cap, t in zip(CAPS, TIER, strict=True):
        margin = 10**12
        for p in range(start, cap + 1):
            delta, joint = bounds(p, t)
            cost = 31999 * delta - 4955 * (p + 4094 - joint)
            margin = min(margin, cost)
        assert margin >= 70000, (start, cap, margin)
        print(start, cap, t, margin, ceil(price(t) * PRECISION))
        start = cap + 1


def joint():
    levels = {0: F(0)}
    for _ in range(4):
        out = {}
        for h, u in levels.items():
            for l, t in zip((0,) + tuple(c + 1 for c in CAPS[:-1]), TIER, strict=True):
                if h + l <= MAXIMUM:
                    out[h + l] = max(out.get(h + l, 0), u + price(t))
        levels = out
    return max(levels.values())


def loss():
    counts = ROWS * sum((t + 1) * (t - r) for t, r, _ in CONFIG)
    masks = ROWS * sum(prefixes(t)[1] for t in TAPS)
    single = risk(22, 9, 1)
    total = earlier * (F(counts, 2**50) + F(masks, LIMIT) + 4 * single)
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    geometry()
    layout()
    print(
        "sum of four biases and selected loss in trillionths",
        ceil(joint() * PRECISION),
        ceil(loss() * PRECISION),
    )
