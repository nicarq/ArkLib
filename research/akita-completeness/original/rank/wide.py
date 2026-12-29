from fractions import Fraction
from itertools import combinations
from random import Random

from fullrank import FINAL, PERM, RAW, basic, marked, where

assert __debug__
HARD = []
SOFT = []
R = {76, 108, 140, 172, 204, 236, 125}
RES = set(range(192, 202))
U = set(range(64, 254)) - PERM - R
P = U - {192, 193}


def test(Q):
    return (
        basic(Q)
        and marked(Q, True)
        and (len(Q) >= 119)
        and (len(Q & set(range(65, 126, 2))) >= 20)
        and (len(Q & set(range(131, 254, 2))) >= 25)
    )


def response(b, A, d, J):
    K = U - J - set(range(192, 206))
    n = len(A)
    s = (max(1024 * d + 2048 * (2 * n - 1), 512 * d + 4096 * n) + 224 + 7199) // 7200
    assert 7200 * s >= max(1024 * d + 2048 * (2 * n - 1), 512 * d + 4096 * n) + 224
    for a in sorted(A, reverse=True):
        L = []
        for l in range(-b % 3, 62, 3):
            c = (64 * b + l) // 3
            W = 64 * a + l
            M = {64 * i + l + u for i in A for u in range(3)} | {c}
            if 3 <= c < 252 and W != c and (W in K) and marked(K - M, True):
                L.append((l, c, M))
        L.sort(key=lambda p: len(p[2] & K))
        for H in combinations(L, s):
            C = {c for l, c, m in H}
            W = {64 * a + l for l, c, m in H}
            if C & W:
                continue
            Q = K - set.union(*(m for l, c, m in H))
            if test(Q):
                check(Q)
                return True
    return False


def rawtest(b, a, prior):
    h = 128 * prior + 2047 + 511 + 2044
    s = (h + 1600 + 1023) // 1024
    assert min(4 * (s * 1024 - h) - 6144, 4 * (s * 2048 - h) - 12288) >= 256
    L = [l for l in range(64) if where(b, l) != None and 64 * a + l not in PERM | R]
    rng = Random(1000 * b + a)
    for _ in range(3000):
        rng.shuffle(L)
        W = set()
        X = set()
        for l in L:
            if where(b, l) in W or 64 * a + l in X:
                continue
            W.add(64 * a + l)
            X.add(where(b, l))
            if len(W) == s:
                break
        if len(W) < s:
            continue
        Q = U - X - {64 * i + t % 64 for i in [1, 2, 3] for t in W}
        if not basic(Q):
            continue
        assert not W & X
        SOFT.append(len(Q))
        return
    raise AssertionError((b, a, prior, s))


def run(order1, order2):
    check(P - FINAL - RES)
    for J, o in [(RES, order1), (RES | FINAL, order2)]:
        for i, b in enumerate(o):
            for n in range(1, 4):
                for A in combinations([1, 2, 3], n):
                    assert response(b, A, 3 * i, J), (b, A, i)
    for a in [1, 2, 3]:
        L = [1, 3, 5, 7, 9, 11, 15, 17, 19] if a == 1 else list(range(9))
        X = {where(29, l) for l in L if l < 12}
        W = {64 * a + l for l in L}
        assert not W & (X | PERM | R)
        Q = P - {64 * i + l for i in range(1, 4) for l in L} - X
        check(Q)
    for i, b in enumerate(RAW):
        for a in [1, 2, 3]:
            rawtest(b, a, 51 + 3 * i)
    print(len(HARD), min(HARD), len(SOFT), min(SOFT))


def remove(Q):
    rank = set()
    for j in sorted(Q):
        if sum(i % 11 == j % 11 for i in rank) >= 8:
            continue
        V = Q - rank - {j}
        if not (
            marked(V, True)
            and V & {92, 230, 236, 242, 248}
            and (min(sum((256 * t + k) % 6 == 0 for k in V) for t in range(3)) >= 10)
        ):
            continue
        if (
            len(V & set(range(65, 126, 2))) < 20
            or len(V & set(range(131, 254, 2))) < 25
        ):
            continue
        rank.add(j)
        if len(rank) == 33:
            return True
    return False


def check(Q):
    assert test(Q) and remove(Q)
    assert not Q & {192, 193}
    HARD.append(len(Q))
    n = min(96, len(Q) - 26)
    top = max(sum(i % 11 == k for i in Q) for k in range(11))
    assert 8 * (n - 13) - 2 * top >= 205 * 3


def local():
    V = set(range(33, 64, 2)) - {47}
    assert {41, 43, 45, 53, 49, 57} <= V
    for b in range(12):
        assert (
            sum(
                (64 * b + l) % 3 == 0 and 3 <= (64 * b + l) // 3 < 252 and (l <= 61)
                for l in V
            )
            >= 2
        )
    assert 2 * 7200 - 14 * 512 >= 256
    for b in range(15, 29):
        n = sum(where(b, l) != None for l in V)
        assert (n * 16 - b) * 512 >= 256
    assert {33, 35, 37, 39} <= V and (4 * 16 - 29) * 128 >= 256


def checks():
    assert RES <= U
    for j in RES:
        for u in [0, 27, 55, 82]:
            t = u + j // 8
            assert 4 <= t < 60 or 65 <= t < 110
            assert (988 + 8 * u + j) // 64 != 15
    for a in [1, 2, 3]:
        assert sum(64 * a + l not in R | PERM | RES for l in range(60, 64)) >= 3
    for h in [64, 128]:
        assert 4 * (16 * 3 * h - 9 * 128) - 32 * 3 * h >= 256
        assert 4 * (16 * 9 * h - 39 * 128 - 2044 - 40) - 32 * 3 * h >= 256
    d = 9 * 128 + 511
    assert d == 1663
    assert 20 * 1024 - d - 9 * 96 >= 17408
    assert (119 - 33 - 26 - 31 - 8) * 1024 - d >= 17408
    assert (119 - 26 - 43 - 2) * 1024 - d - 9 * 96 >= 17408
    g = 119 - 33 - 26 - 43 - 2
    assert 8 * (1024 * g - d) >= 3 * (32768 + 2048)
    assert 8 * (2048 * g - d) - 2 * 256 * g >= 3 * (65536 + 2048)
    assert 33 * 8 - 8 * 2 >= 82 * 3

    def u(k):
        return Fraction(1, 2**k)

    assert len(HARD) + len(SOFT) < 256
    formal = 4 * (u(173) / (1 - u(141)) + u(212) / (1 - u(18)))
    old = 256 * 45 * 3 * 2**222 * (1 + 9 * 4 * 2 ** (32 * 17)) * u(2048)
    charge = 2 * (
        256 * 4096 * (formal + 16 * u(224)) + old + 256 * 48 * u(256) + 2**12 * u(188)
    )
    assert charge < u(149)
    print(float(charge))


if __name__ == "__main__":
    local()
    first = [0, 5, 6, 7, 8, 11, 1, 4, 10, 3, 9, 2]
    second = [0, 6, 5, 8, 4, 7, 1, 9, 2]
    assert (
        sorted(first) == list(range(12))
        and len(second) == len(set(second)) == 9
        and (set(second) <= set(first))
    )
    run(first, second)
    checks()
