from collections import Counter
from fractions import Fraction as F
from math import ceil, comb

from curvature import RANKFAIL
from estimates import FULL, interior
from measure import late, sizes
from observations import (
    CHARGES,
    TRANSFER,
    WEIGHT,
    Q,
    cols,
    delta,
    positions,
    valuations,
)

U0 = frozenset(range(1024))
LABELS = {
    r: frozenset(
        i for i in U0 if 16768 + 11 * i < 256 * (r + 1) and 16778 + 11 * i >= 256 * r
    )
    for r in range(65, 110)
}
COMPLETE = {
    r: frozenset(
        i for i in U0 if 16768 + 11 * i >= 256 * r and 16778 + 11 * i < 256 * (r + 1)
    )
    for r in range(65, 110)
}
NO_TOP = [
    frozenset(
        i
        for c in range(256)
        if 1024 * b <= 48 * c and 48 * c + 15 < 1024 * (b + 1)
        for i, u in cols(c).values()
        if 8 * u % 11 <= 2
    )
    for b in range(12)
]


def bounds():
    assert min(len(x) for x in NO_TOP) == 112
    assert min(len(LABELS[r]) for r in range(66, 109)) == 24
    assert LABELS[65] == frozenset(range(12))
    assert min(len(COMPLETE[r]) for r in range(66, 109)) == 22
    assert len(COMPLETE[65]) == len(COMPLETE[109]) == 11
    for u in range(65, 110):
        assert not any(COMPLETE[u] & COMPLETE[r] for r in range(u + 1, 110))
    for c in range(256):
        m = {i for i, _ in cols(c).values()}
        assert len(m) == 44 and len(m & LABELS[65]) <= 1
        assert all(len(m & x) <= 1 for x in COMPLETE.values())
        assert sorted(Counter(u for i, u in cols(c).values()).values()) == [4] * 11
    for p in range(1024):
        rows = [(z - 15808) // 128 for z in range(p, 30720, 1024) if 15808 <= z < 29760]
        assert set(rows) == {r for r in range(109) if r % 8 == (576 + p) // 128 % 8}
        q = (p - 171) % 512 + 512 * (p // 512)
        live = [b for b in range(16, 29) if (1024 * b + p - 15808) // 128 in FULL]
        assert len(live) >= 5 and all(
            0 <= (1024 * b + q - 15808) // 128 <= 108 for b in live
        )
        openings = [
            (z - 12288) // 32 for z in range(p, 30720, 1024) if 12288 <= z < 15808
        ]
        assert set(openings) == {r for r in range(110) if r % 32 == p // 32}
        for c, t, d, m in positions(p):
            assert c < 256 and t < 256 and c != t
    for p in range(512):
        for a in range(3):
            c = [z // 48 for z in range(p, 12288, 512) if z // 16 % 3 == a]
            assert len(c) == 8 and c == list(range(c[0], 256, 32))
            assert len({i for j in c for i, _ in cols(j).values()}) == 352
    assert all(r == 108 for r in [(1024 * 29 - 15808) // 128])
    assert min(late(FULL)) == 5 and max(late(FULL)) == 6
    assert comb(126, 31) < 2**98 <= comb(127, 31)
    assert WEIGHT == 157792 and CHARGES == (518, 257, 281, 270, 347)
    for r in range(66, 109):
        assert (
            len(COMPLETE[r]) >= 22
            and len(COMPLETE[r] | COMPLETE[65] | COMPLETE[109]) >= 44
        )
        assert all(len(COMPLETE[r] | COMPLETE[j]) >= 44 for j in range(r + 1, 109))
        for end in (None, 65, 109):
            assert min(late(interior(r, 43, end).late_rows)) >= 4
    for n in range(1, 6):
        r = [j for j, f in valuations(2, n)]
        assert not n % 2 or r == [128]
        if n == 2:
            assert r[0] == 64 and r[1] == 96 and valuations(2, 2)[0][1] == F(1, 72)
    normal = comb(128, 4) * ((4 * 30**3 + 1) ** 4 - 1) // 2
    ordinary = (
        F(172, 10**17)
        + 2 * (RANKFAIL / 5 + TRANSFER * F(12 * normal, Q**4))
        + TRANSFER * 218 * F(1, 2**289)
    )
    assert ordinary < F(427, 10**12)
    assert RANKFAIL < F(1, 2**63)
    total = F(204 + 427, 10**12) + 45 * RANKFAIL + TRANSFER * 218 * F(1, 2**289)
    assert total < F(1, 10**9)
    print("slot, T1, E1, high and mixed address checks passed")
    print("exception loss below", ceil(10**15 * total), "in 10**-15")
    for width in (64, 32):
        for o in (False, True):
            print(
                "group",
                width,
                o,
                [min(x for x, w in sizes(width, i, o) if w) for i in (1, 2)],
            )
    for h in (13, 16, 20, 25, 44):
        print(
            "conditional bits", h, max(b for b in range(300) if delta(h)[0] * 2**b <= 1)
        )


def support(keep):
    heights = [sum(i in keep for i, _ in cols(c).values()) for c in range(256)]
    low = min(heights)
    second = min(sorted(heights[j::64])[-2] for j in range(64))
    dense = min(len(x & keep) for x in COMPLETE.values())
    slot = min(len(x & keep) for x in NO_TOP)
    score = []
    for p in range(1024):
        z = []
        for c, t, d, m in positions(p):
            isolated = 0
            for r, (i, u) in cols(c).items():
                if i not in keep:
                    continue
                x = r * 256 + t - 16768
                isolated += int(0 <= x < 11264 and x // 11 not in keep)
            z.append(isolated)
        score.append(sorted(z)[-2])
    return len(keep), low, dense, slot, min(score), second


if __name__ == "__main__":
    bounds()
    for n in range(2, 7):
        for j in range(n):
            v = support(frozenset(range(j, 1024, n)))
            print("period", n, j, *v)
            if n == 5:
                assert v[1] >= 7 and v[2] and v[3] and v[4] >= 1 and v[5] >= 9
            if n in (3, 4):
                assert v[1] >= 8 and v[2] and v[3] and v[4] >= 4
