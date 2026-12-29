import sys
from pathlib import Path

sys.path.extend(
    str(Path(__file__).resolve().parents[1] / z) for z in ("l3", "terminal", "rank")
)
from fractions import Fraction as F
from math import comb

from adapt import base_ns as ns
from first import rr
from law import Q, rec

assert __debug__
assert Q == (2**32 - 99) ** 4
bit = lambda n: F(1, 2**n)
loss = F(4 * comb(10, 2), Q**2)
for i in range(-1, 10):
    for b in [0] if i == -1 else [0, 1]:
        start, n = {
            (6, 0): (288, 32),
            (7, 0): (288, 32),
            (8, 0): (128, 32),
            (9, 1): (960, 64),
        }.get((i, b), (448, 64))
        live = [k for k in range(start, start + n) if i == -1 or k >> i & 1 == b]
        assert len(live) in [32, 64] and start % n == 0
        assert all(320 <= (3 * k) % 512 <= 509 for k in live)
        loss += (
            (Q - 1)
            * F(Q - 1, Q - 2) ** 10
            * rec((1,) * len(live), 1, 16)
            / (Q if i != -1 else 1)
        )
assert loss < bit(184)
for j in range(512):
    keep = [a for a in range(256, 320) if (j - a) % 512 >= 2]
    assert len(keep) >= (62 if 256 <= j <= 320 else 64)
    assert all(0 <= (j - a - 2) % 512 < (j - a - 1) % 512 < (j - a) % 512 for a in keep)
assert sum(r for n, r in ns.values()) == 126
assert sum(n - r for n, r in ns.values()) == 174
assert sum(n for n, r in ns.values()) == 300
assert all(0 <= r < n and n in (4, 5) for n, r in ns.values())
assert (12 * 8 * 36 + 2 * 16 * 81) * 2**114 < Q
assert rr ** (300 * 128) < F(1001, 1000)
assert (1 + bit(24)) ** 160 * rr**640 < F(1001, 1000)
assert (1 - bit(17)) ** (174 * 8) * F(103, 100) > F(1001, 1000)
assert (1 + bit(12)) ** 44 * rr**88 < F(102, 100)
cols = set()
for r in range(12):
    if r == 6:
        continue
    for e in range(4):
        off = r * 64 + e * 16
        begins = [l for l in range((-off) % 3, 14, 3) if (off + l) // 3 < 255]
        assert len(begins) in (4, 5)
        assert all(len({l >> j & 1 for l in begins}) == 2 for j in range(4))
        for h in begins:
            c = (off + h) // 3
            assert c not in cols and not 129 <= c < 141
            cols.add(c)
            assert (
                66
                <= next(k for k in range(66, 109) if (256 * k + c - 16768) % 11 == 0)
                <= 76
            )
assert 11 * 64 * 2 * 2**12 * bit(180) < bit(157)
assert 7 * F(101, 100) ** 7 < 8
back = (
    bit(171)
    + 2 * bit(173)
    + bit(175)
    + bit(182)
    + F(105, 100) * (bit(148) + 1536 * bit(160) + bit(142) + bit(143))
    + 4 * (bit(157) + bit(160) + 64 * bit(151) + 512 * bit(162))
    + 8 * bit(144)
    + F(39, 40) ** 4096
)
print("priced except / 2^-139", float(back * 2**139))
assert back < bit(139)
