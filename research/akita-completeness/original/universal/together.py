import sys
from fractions import Fraction as Q
from pathlib import Path

from grouped import raw, tile
from response import open14, q, root

sys.path.append(str(Path(__file__).resolve().parents[1] / "rank"))
from fullrank import entropy

assert __debug__
scheme = {
    0: {0, 56, 62},
    3: {16, 22, 24, 28, 30},
    6: {52, 14, 58, 60, 46},
    5: {48, 50, 36, 42, 44},
    1: {8, 10, 2, 54},
    2: {18, 34, 20, 26, 12},
    4: {32, 4, 38, 6, 40},
}
colors = {t + d: k for k in scheme for t in scheme[k] for d in [0, 1]}
assert len(colors) == sum(len(a) * 2 for a in scheme.values()) == 64
assert set(colors) == set(range(64))


def bands(k, b):
    return {r for r in range(29) if colors[tile(r, b)] == k}


def union(sets):
    return set().union(*sets)


def columns(r):
    return set(range(r * 64 // 3, (r * 64 + 63) // 3 + 1))


def touched(r):
    assert 15 <= r <= 28
    return {(r * 1024 + j - 15808) // 128 for j in range(1024) if r * 1024 + j >= 15808}


def lows(k):
    return union(bands(k, b) for b in range(4))


def ysets(k):
    ty = union(touched(r) for r in lows(k) if r >= 15)
    return ty & set(range(65)), ty - set(range(65))


def check():
    root()
    open14()
    entropy()
    for k in range(7):
        F, Y = ysets(k)
        assert len(F) in (9, 14) and max(Y) <= 108
        for b in range(10):
            h = bands(k, b)
            assert len(h & set(raw)) == 1
            assert len(h & set(range(23, 29))) <= 1
            assert len(h & {12, 13}) <= 1
            assert len(h & {14, 15}) <= 1
            assert len(h) <= 6
            assert all(r + 1 not in h for r in h if r < 11)
            if b < 4:
                assert len(h) <= 5
                assert h & set(raw) == {16 + k}
                if 6 in h:
                    assert len(F) == 9
        print(k, len(F), sorted(Y), sorted(lows(k) & set(range(12))))


def zcheck():
    vals = []
    for k in range(7):
        for b in range(10):
            F, _ = ysets(k)
            h = bands(k, b)
            for r in h & set(range(12)):
                if b >= 4:
                    W = {u for u in range(39, 61) if (64 * r + u) % 3 == 0}
                    for j in range(12):
                        assert all(not 129 <= (64 * j + u) // 3 <= 140 for u in W)
                    late = union(touched(y) for y in h if y >= 23)
                    choices = set(range(66, 109)) - late
                    if 14 in h:
                        choices -= set(range(66, 96))
                    assert choices
                    n = len(W)
                    assert n >= 7
                    d = 511 + 128 * (len(h) - 1)
                    for sign in (1, 2):
                        bits = (2 * 2048 - 512) * n - (8 // sign) * d - 2048 * sign
                        vals.append((bits, r, k, b, sign, n, d))
                else:
                    W = {u for u in range(64) if (64 * r + u) % 3 == 0}
                    if 15 in h:
                        W -= {26, 27}
                        assert 14 not in h
                    n = len(W)
                    assert n >= 17
                    for sign in (1, 2):
                        d = 511 + 636 + 128 * (len(h) - 1) + 1024 * sign * len(F)
                        bits = (
                            7200 * n
                            - (8 // sign) * d
                            - 2048 * sign
                            - int(r == 6) * 65536
                        )
                        vals.append((bits, r, k, b, sign, n, d))
    print("Z margin", min(vals))
    assert len(vals) == 240
    assert min(vals)[0] > 1000


def ycheck():
    vals = []
    for k in range(7):
        F, Y = ysets(k)
        o = lows(k)
        assert not {14, 15}.issubset(o)
        occupied = union(columns(r) for r in o if r < 12)
        initial = sum(len(bands(k, b) & set(range(23))) for b in range(4))
        d = 511 + 636 + 128 * initial
        for j, t in enumerate(sorted(Y)):
            clean = set(range(2, 254)) - occupied
            if t == 65:
                clean = {c for c in clean if c >= 130}
            n = len(clean)
            fee = (65536 if 6 in o or 15 in o else 0) + 16384 * int(bool(o & {14, 15}))
            for sign in (1, 2):
                rank = (n - len(F) - j) * 1024 * sign - d
                bits = 2 * rank - 32768 * sign - fee
                vals.append((bits, k, t, sign, n, d, len(F), j, fee))
        assert len(F) + len(Y) <= 32
        assert d <= 511 + 636 + 4 * 5 * 128
        for b in range(4):
            for r in bands(k, b) & set(range(23, 29)):
                if r == 23:
                    assert k == 4 and sorted(Y) == list(range(65, 69))
                    n = 28
                    count = len(F) + 4
                else:
                    n = 64
                    count = len(F) + len(Y)
                assert 4 * ((n - count) * 1024 - d) - 4096 > 20000
    print("Y margin", min(vals))
    assert min(vals)[0] > 1000


def base():
    def p(e):
        return Q(1, 2**e)

    assert 2 * 255 + 2 * 63 == 636
    assert 2**10 == 1024
    assert Q(2**32, q) ** (128 * 300) < Q(1001, 1000)
    assert 2**32 - 99 == q
    low = Q(q**64 * (33**2) ** (1024 + 2 * 128), q**1024)
    high = Q(q**64 * (33**2) ** (511 + 2 * 128), q**1024)
    assert 140 * (low + high) < p(15500)
    assert 416 == 13 * 32 and 416 == 26 * 16
    cost = 511 + 636 + 3 * 128
    score15 = (26 - 14) * 1024 - cost
    assert 4 * score15 - 4096 >= 35000
    for r in range(23, 29):
        local = [j for j in range(1024) if (1024 * r + j - 15808) // 128 >= 65]
        assert len(local) >= (448 if r == 23 else 1024)
        assert all((1024 * r + j - 15808) // 128 <= 108 for j in local)
        assert 4 * (64 * len(local) - 511 - 636 - 4 * 5 * 128) - 4096 >= 90000
    assert 4 * (192 * 64 - 511 - 5 * 128) - 4096 >= 40000
    assert (29 * 1024 - 15808) == 108 * 128 + 64
    for b in range(4, 10):
        k = colors[tile(29, b)]
        h = bands(k, b)
        assert not (h & {15, 28})
        assert len(h) <= 5
        assert max(union(touched(t) for t in h if t >= 15)) < 108
    for k in range(7):
        o = lows(k)
        assert len(o & {14, 15}) <= 1
        for r in range(12):
            for c in columns(r):
                assert all(16768 <= 256 * t + c < 28032 for t in range(66, 109))
        for b in range(4):
            for r in bands(k, b) & set(range(12)):
                if 15 in bands(k, b):
                    assert not 14 in bands(k, b)
    total = p(10970) + p(7700) + p(15500) + p(182) + 20 * p(178) + 2**33 * p(1000)
    assert total + Q(101, 100) * p(175) < p(173)
    print("joint rank and comparison exception < 2^-173")


if __name__ == "__main__":
    check()
    zcheck()
    ycheck()
    base()
