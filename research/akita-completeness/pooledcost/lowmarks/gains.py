from fractions import Fraction as F
from math import ceil, comb, floor

import counts as C
from counts import B


def colex_joint():
    single = [0] * 128
    joint = [0] * 128
    forced = set()
    for n, k in C.layers():
        for i in range(128):
            if i >= n and i not in forced:
                continue
            single[i] += comb(n - (i < n), k - (i < n))
            for d in range(1, 128):
                j = (i + d) % 128
                if j >= n and j not in forced:
                    continue
                h = (i < n) + (j < n)
                if k >= h:
                    joint[d] += comb(n - h, k - h)
        forced.add(n)
    assert sum(single) == B * 31 and sum(joint) == B * 31 * 30
    assert max(single) * 1000 <= 246 * B
    assert max(joint) * 1000 <= 246 * 31 * B
    print(
        "single and circular pair, conditional ppm",
        ceil(max(single) * 10**6 / B),
        ceil(max(joint) * 10**6 / (31 * B)),
    )


def inactive():
    F32 = C.marks()[32]
    assert F32 == 6018 and C.floor_gain(0, 0, 8) > F32
    for t in range(40):
        assert 10**6 * C.signed(126, 31, t) >= -comb(126, 31)
    assert 7168 * F(comb(126, 31), B) * (1 - F(1, 10**6)) >= 6018
    for u in range(-8, 8):
        assert 32 * (C.GRID - C.cos_bound(32 * u)[1]) >= C.GRID * u * u
    e = F(2**28, C.Q) + F(11, C.Q**4)
    assert 6018 * (1 - 2 * e) >= 5265
    assert 6018 * (1 - F(296001, 10**6)) >= 4236
    print("inactive gain", floor(6018 * (1 - F(296001, 10**6))))
