from fractions import Fraction
from functools import cache
from math import comb


@cache
def moment(v, k):
    if len(v) == 1:
        return v[0] * k
    l, r = v[: len(v) // 2], v[len(v) // 2 :]
    if not any(l):
        return moment(r, k)
    if not any(r):
        return moment(l, k)
    first = (moment(l, k * 2) + moment(r, k * 2)) // 2
    if k == 1:
        return first
    second = (
        8 * (127 - (comb(k, 2) - 1).bit_length())
        + (moment(l, k - 1) + moment(r, k - 1)) // 2
    )
    return min(first, second) - 8


def opening(U, a):
    patterns = {
        tuple(
            22 if c in U and (8 * (256 * a + c - 16768) + k) % 11 < 8 else 0
            for c in range(256)
        )
        for k in range(8)
    }
    for lost in range(-1, 9):
        cut = 7 if lost != 7 else 6
        m = min(
            moment(
                tuple(
                    v
                    for c, v in enumerate(p)
                    if (c >> cut) & 1 == s and (lost in [-1, 8] or (c >> lost) & 1 == b)
                    for _ in range(8 if lost == 8 else 16)
                ),
                1,
            )
            for p in patterns
            for s in (0, 1)
            for b in (0, 1)
        )
        assert m >= 8 * (368 if lost == -1 else 267)


assert __debug__
q = 2**32 - 99
starts = [*range(272, 352, 8), *range(352, 512, 16)]
targets = [86, 88, 86, 88, 91, 88, 91, 88, 91, 88, *([97] * 5), *([103] * 5)]
anchors = [
    106,
    106,
    105,
    105,
    105,
    105,
    100,
    100,
    100,
    100,
    100,
    108,
    108,
    108,
    94,
    94,
    94,
    94,
    94,
    100,
]


def groups(t, W):
    return {
        g
        for g in range(8192)
        if set(
            range(
                16768 + 11 * g // 8 - 256 * t, 16768 + (11 * g + 10) // 8 - 256 * t + 1
            )
        )
        <= W
    }


def check(j, t, a):
    J = range(j, j + (16 if j >= 352 else 8))
    C = {(512 * r + k) // 3 for k in J for r in range(6)}
    terms = {
        (u, k): divmod(64 * u + k // 8 - 414, 10)
        for u in range(6, 11)
        for k in J
        if 512 * u + k >= 3312
    }
    rows = {r for (u, k), (r, b) in terms.items() if u != 10}
    bands = {b for r, b in terms.values()}
    assert all(512 * 11 + k in range(5840, 5872) or 512 * 11 + k >= 5904 for k in J)
    assert all(k >= 240 or k // 8 == 28 for k in J)
    targetrows = {r for (u, k), (r, b) in terms.items() if u == 10}
    assert len(targetrows) == 1
    r = next(iter(targetrows))
    assert r not in rows
    assert 5 + 8 * (r - 16) <= t < 12 + 8 * (r - 16)
    V = {(1024 * v + c) // 48 for v in range(12) for c in C} | {
        (1024 * v + c) // 48 for v in rows & set(range(12)) for c in range(1024)
    }
    W = set(range(256)) - V
    O = {
        (1024 * v + c - 12288) // 32
        for v in range(12, 16)
        for c in C
        if v * 1024 + c < 15808
    }
    if 14 in rows:
        O |= set(range(64, 96))
    if 15 in rows:
        O |= set(range(96, 110))
    assert not C & set(range(192, 224))
    assert not C & set(range(352, 416))
    assert a not in O and a != t
    assert not C & set(range(416, 432))
    U = W - {2 * a, 2 * a + 1}
    if j in range(352, 480):
        opening(U, a)
    else:
        assert C.isdisjoint(
            set(range(688, 752))
            | set(range(760, 768))
            | set(range(800, 832))
            | set(range(836, 840))
        )
        U = W
    anchor = {((256 * a + c - 16768) * 8 + d) // 88 for c in U for d in range(8)}
    assert min(anchor) >= 640
    top = max(
        sum((8 * (256 * a + c - 16768) + k) % 11 == 10 for c in U) for k in range(8)
    )
    gain = (len(U) * 8 - top * 2) // 3 - 64
    assert gain >= 325
    source = {g for g in groups(t, W) if g // 512 not in bands and g >= 2048}
    assert len(source) >= 53
    assert min(source) // 8 > 255
    assert not anchor & {g // 8 for g in source}
    cells = {c for c in C if 15808 + 128 * t <= r * 1024 + c < 15808 + 128 * (t + 1)}
    assert len(cells) <= 6
    key = [
        set(
            range(
                8 * (t - (82 if t >= 82 else 55)), 8 * (t - (82 if t >= 82 else 55)) + 8
            )
        )
    ]
    for b in {b for (u, k), (v, b) in terms.items() if u == 10}:
        z = 8 * t + 988 - 64 * r + 64 * b
        key.append(set(range(z, z + 8)))
    assert len(set.union(*key)) == len(key) * 8
    print(j, a, t, len(W), gain, len(source), len(cells), sorted(bands))


for args in zip(starts, targets, anchors, strict=True):
    check(*args)
assert 4 * Fraction(1, 2**325 - 1) < Fraction(1, 2**322)
assert 16 * Fraction(1, 2**197 - 1) < 1
Q = q**4
bad = Fraction(4 * 66, Q**2) + 512 * 256 * (Q - 1) * Fraction(Q - 1, Q - 2) ** 12 * (
    Fraction(1, 2**368) + Fraction(24, Q * 2**267)
)
assert 2 * bad * 2**218 < 1
assert q**256 * 2**322 < q**341
assert Fraction(1, 2**737) + Fraction(1, 2**218) + Fraction(1, 2**161) + Fraction(
    2, 2**15000
) < Fraction(1, 2**160)
assert 53 * 256 - 2558 - 512 > 2048 + 1024
assert 2 ** (6 * 512 + 30000) < q ** (2048 - 512)
assert len(starts) * Fraction(1, 2**160) < Fraction(1, 2**155)
