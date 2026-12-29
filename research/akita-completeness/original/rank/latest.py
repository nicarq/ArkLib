from fractions import Fraction as F
from itertools import combinations

from fullrank import PERM, where
from qproof import CASES, deficit
from wide import R, U

assert __debug__
Z = [*range(304, 318), 240, *range(272, 286), *range(241, 254)]
W = {1, 15, 17, 19, 27}
C = {5, 6, 15, 16, 17, 26, 27}
T4 = {16 * b + t for b in (4, 5, 6) for t in (5, 7, 12)} | {96, 102}
Q = U - {32 * a + t for a in range(2, 8) for t in W | C} - T4
J = {j for j in Q if j % 64 >= 60} | {192, 194, 195}
P = Q - J
D = {196, 199, 205, 206}
V = P - D
ORDER = [4, 7, 10, 1, 11, 0, 3, 5, 8, 6, 9, 2]
assert len(Q) == 112 and len(P) == 100
assert sorted(ORDER) == list(range(12))
assert D == P & {2 * t + h for t in (96, 97, 98, 99, 102, 103, 104) for h in range(2)}


def profile(T, AB, Z, e, details=False):
    U = T - {64 * a + l for B in AB for a in B for l in Z}
    H = {j for j in T if j >= 130}
    L = {j for j in T if j < 126}

    def loss2(X):
        return sum(len({j % 64 for j in X if j // 64 in A} & Z) for A in AB)

    cols = {j for j in U if j % 2}
    if deficit(U) > 0:
        return -(10**8)
    if e:
        if len(cols & set(range(133, 192, 2))) < (9 if e == 895 else 7):
            return -(10**8)
        if e >= 767 and not cols & set(range(219, 256, 2)):
            return -(10**8)
        if e >= 639 and not cols & set(range(69, 128, 2)):
            return -(10**8)
    high = 2 * (len(H) - 26 - 6 * int(bool(e))) - loss2(H)
    low = max(
        2 * (len(L) - deficit(H & U)) - loss2(L), 2 * (len(L) - deficit(H)) - loss2(T)
    )
    full = 2 * (len(T) - 70) - loss2(T)

    def margin(g, n):
        return min(
            1339 * (512 * g - e) // 500 - 32768,
            max(2 * (1024 * g - e), (8 * (1024 * g - e) - 512 * n) // 3) - 65536,
        ) - 2048 * (sum(map(len, AB)) - len(AB))

    margins = [
        margin(high, len(H) - 26),
        margin(low, len(L)),
        margin(full, len(T) - 70),
    ]
    if details:
        return (margins, (high, low, full), len(T), [j for j in U if j % 2])
    return min(margins)


def response(b, i, AB, best=False):
    t = len(AB)
    n = sum(map(len, AB))
    L = [
        l
        for l in range(62)
        if (l + b) % 3 == 0
        and 3 <= (64 * b + l) // 3 < 252
        and all(any(l + 64 * a in V for a in A) for A in AB)
    ]
    bests = -(10**8)
    data = None
    for e in [895, 767, 639, 511, 0]:
        s = (2048 * n + 224 + (8 // t) * (384 * i + 1663 + 2047 - e) + 7199) // 7200
        for h in combinations(L, s):
            T = V - {(64 * b + l) // 3 for l in h}
            if any(all(l + 64 * a not in T for a in A) for l in h for A in AB):
                continue
            Z = {l + u for l in h for u in range(3)}
            p = profile(T, AB, Z, e)
            if p > bests:
                bests = p
                data = (e, h, profile(T, AB, Z, e, True))
            if p >= 174 and not best:
                return (p, (e, h))
    return bests, data


def zcheck():
    assert 5**500 < 2**1161
    assert not P & {218, 219}
    assert all(26 + 2 + 29 + 6 <= 70 for _ in ORDER)
    late = [u for u in range(96, 109) if u not in [96, 97, 104]] + [96, 97, 104]
    for i, u in enumerate(late):
        assert 58 + i + len({2 * u, 2 * u + 1} & P) <= 70
    margins = []
    for i, b in enumerate(ORDER):
        for AB in CASES:
            p, (e, h) = response(b, i, AB)
            s = len(h)
            assert e in [0, 639, 895]
            assert (
                7200 * s
                - 8 // len(AB) * (384 * i + 1663 + 2047 - e)
                - 2048 * sum(map(len, AB))
                >= 224
            )
            assert p >= 174
            margins.append(p)
    assert sum(x < 250 for x in margins) <= 2
    assert (
        min(
            9 * max(abs(128 * h - r), 64 * h - 12) - (2 * r - 1 + 64 * h)
            for r in range(1, 257)
            for h in range(3)
        )
        >= 8
    )
    print("weighted", len(margins), min(margins))


def schedule():
    assert T4.isdisjoint(PERM)
    assert T4.isdisjoint({32 * a + t for a in range(2, 8) for t in W})
    F0 = {16 * t + h for t in W for h in range(16)}
    assert len(Z) == len(set(Z)) == 42
    assert all(
        sorted(k % 3 for k in Z[i : i + 3]) == [0, 1, 2] for i in range(0, 30, 3)
    )
    assert sorted(j % 3 for j in Z[30:]) == [0] * 4 + [1] * 4 + [2] * 4
    assert all({32 * a + t for t in W}.isdisjoint(PERM | R) for a in range(2, 8))
    for i, j in enumerate(Z):
        assert set(range(j, j + 3)) <= F0 and not set(range(j, j + 3)) & set(Z[:i])
        for b in (j % 3, 3 + j % 3):
            c = (512 * b + j) // 3
            assert 3 * c == 512 * b + j and c % 512 not in Z[: i + 1]
            assert (c % 512) // 16 in C
            assert any(
                where(r, c // 16) != None and where(r, c // 16) < 64 for r in [18, 19]
            )
    late = set(range(432, 440))
    lo = list(range(16, 32))
    hi = sorted(F0 - set(lo) - late - set(Z))
    assert len(hi) == 14 and min(hi) >= 240
    for j in lo + hi:
        for b in [8, 9, 10, 6 if j >= 240 else 11]:
            assert 3312 <= 512 * b + j < 5712
    print("low", lo, "high", hi)


def u(n):
    return F(1, 2**n)


def accounting():
    z = 7 * 60 * u(320)
    for h in range(1, 4):
        d = 1536 * h
        for _ in range(10):
            d = 2 * d // 3
        z += [3, 3, 1][h - 1] * u(320 * 4 * h - 32 * d)
    d, tail = 3840, 1536
    for i in range(11):
        d, tail = 5 * d // 7, tail // 2
    assert (d, tail) == (93, 0)
    y = (22 * 5) * u(512) + u(8 * 512 - 32 * d)
    assert 2 * (4096 * z + y) < u(290)
    projection = 2 * (
        2 * 2 * 45 * 3 * u(174) + 840 * 45 * 3 * u(250) + 12 * 63 * 4096 * u(224)
    )
    assert projection < u(162)
    opening = (
        2
        * 420
        * (8 * 3 * 256 * u(31 * 8) + u(31 * 256) + 255 * u(31 * 6) + 3 * u(31 * 256))
    )
    assert opening < u(165)
    print(float(projection), float(opening), float(2 * (4096 * z + y)))


if __name__ == "__main__":
    zcheck()
    schedule()
    accounting()
