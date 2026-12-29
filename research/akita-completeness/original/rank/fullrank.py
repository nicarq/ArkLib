from fractions import Fraction as F
from itertools import combinations
from random import Random

assert __debug__
ALL = set(range(32, 254))
PERM = {2 * t + 24 for t in range(4, 34)} - {76} | {226}
RES = set(range(192, 212, 2))
FINAL = {64 * a + l for a in range(4) for l in range(60, 64)}
ORDER = [11, 5, 8, 2, 0, 6, 7, 10, 4, 1, 3, 9]
SHORT = [11, 5, 8, 2, 4, 7, 10, 3, 9]
RAW = [22, 19, 26, 23, 16, 17, 18, 20, 21, 24, 25, 27, 28]
HARD = []
SOFT = []


def entropy():
    def moment(n):
        cos = [
            1000000000,
            923879533,
            707106782,
            382683433,
            0,
            -382683432,
            -707106781,
            -923879532,
        ]
        assert 707106781**2 * 2 < 10**18 < 707106782**2 * 2
        assert 4 * 923879532**2 < (2000000000 + 2 * 707106781) * 10**9
        assert 4 * 923879533**2 > (2000000000 + 2 * 707106782) * 10**9
        assert 70710678119**2 * 2 > 10**22
        assert 4 * 382683432**2 < (200000000000 - 2 * 70710678119) * 10**7
        assert 4 * 382683433**2 > (2000000000 - 2 * 707106781) * 10**9

        def re(x):
            return (
                cos[x % 16]
                if x % 16 < 8
                else (-1000000000 if x % 16 == 8 else cos[16 - x % 16])
            )

        from math import isqrt

        def atom(i):
            q = sum(re(i * (x - y)) for x in range(n) for y in range(n))
            return F(isqrt(q * 10**9) + 1, n * 10**9)

        return sum(atom(i) ** 7 for i in range(16)) / 16

    a, b = moment(8), moment(5)
    assert a < b
    c = a**7 * b * (F(5, 4) * (1 + F(1, 2048))) ** 7
    assert c**8 * 2**225 < 1


def marked(Q, skip=False):
    for i in range(int(skip), 4):
        y = {t for t in range(32) if 64 * i + 2 * t + 1 in Q}
        if not {20, 21, 22, 26} <= y or not y & {24, 27} or not y & {28, 29, 30, 31}:
            return False
    return len(Q & set(range(133, 192, 2))) >= 11


def basic(Q):
    return (
        len(Q) >= 87
        and bool(Q & {92, 230, 236, 242, 248})
        and min(sum((256 * t + j) % 6 == 0 for j in Q) for t in range(3)) >= 10
        and len(Q & set(range(33, 126, 2))) >= 17
        and len(Q & set(range(131, 254, 2))) >= 17
    )


def hard(Q, skip=False):
    assert basic(Q) and marked(Q, skip)
    assert len(Q) >= 127 and not Q & {192, 193}
    assert len(Q & set(range(33, 126, 2))) >= 24
    assert len(Q & set(range(131, 254, 2))) >= 25
    for i in range(8):
        assert sum((8 * (96 * 256 + j - 16768) + i) % 11 == 10 for j in Q) <= 21
    HARD.append(len(Q))


def bit(J):
    W = {33, 35, 37, 39}
    assert not W & (PERM | J)
    hard(ALL - PERM - J - W - set(range(47, 53)) - {192, 193})
    assert min((64 * 4 - 32) * h for h in [64, 128]) > 256


def response(b, A, d, J, long=False, skip=False):
    K = ALL - PERM - J - set(range(192, 206))
    n = len(A) + int(long)
    d += 3 * int(skip) - int(long)
    s = (max(1024 * d + 2048 * (2 * n - 1), 512 * d + 4096 * n) + 224 + 7199) // 7200
    assert 7200 * s >= max(1024 * d + 2048 * (2 * n - 1), 512 * d + 4096 * n) + 224

    def options():
        for a in A:
            L = []
            for l in range((-b) % 3, 62, 3):
                if a != 0 and l >= 30 and not long:
                    continue
                c = (64 * b + l) // 3
                W = 64 * a + l
                M = {
                    64 * i + l + u for i in A + ([0] if long else []) for u in range(3)
                } | {c}
                if 3 <= c < 252 and W != c and W in K and marked(K - M, skip):
                    L.append((l, c, M))
            for H in combinations(L, s):
                C = {c for l, c, m in H}
                W = {64 * a + l for l, c, m in H}
                if C & W:
                    continue
                Q = K - set.union(*(m for l, c, m in H))
                if not marked(Q, skip):
                    continue
                yield (
                    len(Q),
                    len(Q & set(range(131, 254, 2))),
                    len(Q & set(range(33, 126, 2))),
                    a,
                    tuple(sorted(W)),
                    Q,
                )

    x = max(options())
    hard(x[-1], skip)


def early():
    hard(ALL - PERM - RES - FINAL - {192, 193})
    for J, order in [(RES, ORDER), (RES | FINAL, SHORT)]:
        bit(J)
        for i, b in enumerate(ORDER):
            response(b, [0], i + 1, J, skip=True)
        for i, b in enumerate(order):
            for n in range(1, 4):
                for A in combinations([1, 2, 3], n):
                    response(b, list(A), 13 + 3 * i, J, long=2 not in A)
    for h in [64, 128]:
        assert 4 * (16 * 2 * h - 9 * 128) >= 32 * h + 256
        assert 4 * (16 * 4 * h - 9 * 128) >= 32 * 4 * h + 256


def where(b, l):
    i = 64 * b - 988 + l
    t = i // 8
    if not (4 <= t < 60 or 65 <= t < 110):
        return None
    return i - 8 * max(u for u in (0, 27, 55, 82) if u <= t)


def raw(b, A, a, prior, before=False):
    h = 128 * prior + 2047 + 511 + (0 if before else 2044)
    n = 1 if not a else 4
    cost = 2048 if not a else 2048 * 5
    s = (
        max((cost + 256) // 4 + h, ((4096 * n + 256) // 4 + h + 1) // 2) + 1023
    ) // 1024
    assert min(4 * (s * 1024 - h) - cost, 4 * (s * 2048 - h) - 4096 * n) >= 256
    L = [
        l
        for l in range(0 if a else 32, 64)
        if where(b, l) != None and 64 * a + l not in PERM
    ]
    rng = Random(1000 * b + a)
    for _ in range(3000):
        rng.shuffle(L)
        W = set()
        X = set()
        for l in L:
            if where(b, l) in W or 64 * a + l in X:
                continue
            W.add(64 * a + l)
            if not before:
                X.add(where(b, l))
            if len(W) == s:
                break
        if len(W) < s:
            continue
        Q = (
            ALL
            - PERM
            - X
            - {64 * i + t % 64 for i in A for t in W}
            - (RES if before else set())
        )
        if not basic(Q):
            continue
        assert not W & X and not (before and W & RES)
        SOFT.append(len(Q))
        return
    raise AssertionError((b, A, a, prior, s))


def later():
    for i, b in enumerate(RAW[:3]):
        raw(b, [0], 0, 65 + i, True)
    for j in RES:
        for start in [0, 27, 55, 82]:
            t = start + j // 8
            assert 4 <= t < 60 or 65 <= t < 110
            b, l = divmod(988 + 8 * start + j, 64)
            assert b != 15 and (b not in RAW[:3] or l < 32)
    for a in [1, 2, 3]:
        L = [1, 3, 5, 7, 9, 11, 15, 17, 19, 21, 23, 25] if a == 1 else list(range(12))
        X = {where(29, l) for l in L if l < 12}
        W = {64 * a + l for l in L}
        assert not W & (X | PERM)
        hard(ALL - PERM - {64 * i + l for i in range(1, 4) for l in L} - X - {192, 193})
        for h in [64, 128]:
            assert 4 * (16 * h * len(W) - 56 * 128 - 2044 - 40) - 32 * 3 * h >= 256
    for i, b in enumerate(RAW[3:]):
        raw(b, [0], 0, 71 + i)
    for i, b in enumerate(RAW):
        for a in [1, 2, 3]:
            raw(b, [0, 1, 2, 3], a, 80 + 3 * i)
    assert 4 * (16 * 4 * 64 - 9 * 128) >= 32 * 5 * 64 + 256
    for b in range(15, 30):
        assert sum(where(b, l) != None for l in range(64)) >= 4


def error():
    def u(n):
        return F(1, 2**n)

    assert len(HARD) + len(SOFT) < 256
    assert (127 - 36 - 26 - 43 - 2) * 1024 - 2047 >= 18432
    assert (127 - 36 - 26 - 30 - 8) * 1024 - 2047 >= 18432
    assert 21 * 1024 - 2047 - 2048 >= 16384 + 1024
    assert 24 * 1024 - 2047 - 2048 >= 16384 + 1024
    assert 17 * 1024 >= 16384 + 1024
    assert ((101 - 16) * 8 - 21 * 2) // 3 >= 212 and (36 * 8 - 21 * 2) // 3 >= 82
    formal = 4 * (u(180) / (1 - u(148)) + u(212) / (1 - u(18)))
    old = 256 * 45 * 3 * 2**222 * (1 + 9 * 4 * 2 ** (32 * 17)) * u(2048)
    charge = 2 * (
        256 * 4096 * (formal + 16 * u(224)) + old + 256 * 48 * u(256) + 2**12 * u(188)
    )
    assert charge < u(155)
    assert u(148) + u(157) + charge < u(147)
    print("windows", len(HARD), min(HARD), len(SOFT), min(SOFT), "added", float(charge))


if __name__ == "__main__":
    entropy()
    early()
    later()
    error()
