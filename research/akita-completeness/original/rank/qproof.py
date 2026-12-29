from fractions import Fraction as F
from itertools import combinations
from random import Random

from fullrank import where
from globalsetup import Q

assert __debug__
J = {j for j in Q if j % 64 >= 60} | {192, 194, 195}
P = Q - J
D = {196, 199, 205, 206}
DONORS = [96, 97, 98, 99, 102, 103, 104]
AA = [tuple(i + 1 for i in range(3) if m >> i & 1) for m in range(1, 8)]
CASES = [(A,) for A in AA] + [(A, B) for ia, A in enumerate(AA) for B in AA[: ia + 1]]
ORDER = [4, 7, 10, 11, 6, 0, 5, 8, 1, 3, 9, 2]
RAW = [29, 23] + [i for i in range(16, 29) if i != 23]
assert sorted(ORDER) == list(range(12)) and sorted(RAW) == list(range(16, 30))
assert (
    len(Q) == 120
    and len(P) == 108
    and P & {2 * t + h for t in DONORS for h in range(2)} == D
)
V = P - D


def deficit(S):
    d = 0
    for b in [34, 35, 36]:
        X = {j for j in S if (j - 2 * b) % 6 == 0}
        k = int(b == 34 and bool(X & {92, 230, 236, 242, 248}) or b == 35 and bool(X))
        d += 8 + int(b != 36) - k - min(8, max(0, len(X) - k - 1))
    return d


def profile(T, AB, Z):
    U = T - {64 * a + l for B in AB for a in B for l in Z}
    H = {j for j in T if j >= 130}
    L = {j for j in T if j < 126}

    def loss2(X):
        return sum(len({j % 64 for j in X if j // 64 in A} & Z) for A in AB)

    high = 2 * (len(H) - 26) - loss2(H)
    low = max(
        2 * (len(L) - deficit(H & U)) - loss2(L), 2 * (len(L) - deficit(H)) - loss2(T)
    )
    g = min(low, high, 2 * (len(T) - 70) - loss2(T))
    price = min(8 * 512 * g // 3 - 32768, 2 * 1024 * g - 65536) - 2048 * (
        sum(map(len, AB)) - len(AB)
    )
    return deficit(U) == 0 and price >= 1024


def response(b, i, AB):
    t = len(AB)
    n = sum(map(len, AB))
    L = [
        l
        for l in range(62)
        if (l + b) % 3 == 0
        and 3 <= (64 * b + l) // 3 < 252
        and all(any(l + 64 * a in V for a in A) for A in AB)
    ]
    s = (2048 * n + 224 + (8 // t) * (384 * i + 1663 + 2047) + 7199) // 7200
    assert 7200 * s - (8 // t) * (384 * i + 1663 + 2047) - 2048 * n >= 224
    for h in combinations(L, s):
        T = V - {(64 * b + l) // 3 for l in h}
        if any(all(l + 64 * a not in T for a in A) for l in h for A in AB):
            continue
        if profile(T, AB, {l + u for l in h for u in range(3)}):
            return h
    raise AssertionError((b, i, AB))


def raw(b, i, AB):
    h = 128 * (48 + 3 * i) + 4602
    A = set.union(*(set(a) for a in AB))
    k = 2048 * sum(map(len, AB))
    rng = Random(100 * b + 10 * i + sum(A))
    L = [
        l
        for l in range(64)
        if b != 29
        and where(b, l) != None
        or b == 29
        and (14 <= l <= 25 or 27 <= l <= 46 or l < 12)
    ]
    L = [l for l in L if any(64 * a + l in Q for a in A)]

    def clean(S):
        if b == 29:
            return (
                Q
                - {64 * a + l for a in A for l in range(47, 53)}
                - {where(b, l) for l in S if l < 12}
            )
        return Q - {where(b, l) for l in S}

    def score(S, T):
        r = [sum(l in {j % 64 for j in T if j // 64 in B} for l in S) for B in AB]
        n = sum(r) * 1024 - h
        if b != 29:
            return 4 * n - k
        n -= 40
        return (
            n
            + 3
            * max(
                0,
                n
                - sum(sum(64 * a + l in T for l in S if l >= 27) for B in AB for a in B)
                * 1024,
            )
            - k
        )

    for it in range(400):
        rng.shuffle(L)
        L.sort(
            key=lambda l: (
                (int(where(b, l) in Q and (b != 29 or l < 12)) + int(l % 2 == 0))
                * int(it % 2 == 0)
            )
        )
        S = set()
        for l in L:
            X = S | {l}
            T = clean(X)
            if score(X, T) <= score(S, clean(S)) or not profile(T, AB, X):
                continue
            S = X
            if score(S, T) >= 256:
                return S
    raise AssertionError((b, i, AB))


def reserved():
    Jb = {j for j in J if j < 216}
    assert len(Jb) == 10
    for j in Jb:
        for u in [0, 27, 55, 82]:
            t = u + j // 8
            assert 4 <= t < 60 or 65 <= t < 110
            assert (988 + 8 * u + j) // 64 != 15
    for AB in CASES:
        L = [{j % 64 for j in J if j // 64 in B and j % 64 >= 60} for B in AB]
        d = 2044 * int(any(b != 3 for B in AB for b in B))
        assert 4 * (1024 * sum(map(len, L)) - d) - 2048 * sum(map(len, AB)) >= 256


def opening():
    marks = {20, 21, 22, 26, 28}
    for a in [1, 2, 3]:
        assert {64 * a + 2 * t + 1 for t in marks} <= P
    assert len(P & set(range(133, 192, 2))) >= 11
    cols = [64, 66, 68, 80, 226]
    assert [x.bit_length() for x in (u ^ 64 for u in cols[1:])] == [2, 3, 5, 8]
    for i in range(1, 8):
        assert {x >> i & 1 for x in cols + [11]} == {0, 1}


def first():
    H = {j for j in P if j >= 130}
    L = {j for j in P if j < 126}
    assert len(L) == 30 and len(H) == 77 and deficit(H - {218, 219}) == 0
    assert all(sum((j - 2 * b) % 6 == 0 for j in P) >= 19 for b in range(3))
    assert not P & {192, 193}
    assert (
        max(
            sum((8 * (256 * 96 + j - 16768) + i) % 11 == 10 for j in P)
            for i in range(8)
        )
        <= 12
    )
    for r in range(1, 2049):
        if r >= 296:
            assert 2 * (38 * r - 1663) - 32 * (2 * r - 1) >= 256
            continue
        n = (
            108
            if r == 1
            else 82
            if r <= 24
            else 54
            if r <= 63
            else 60
            if r <= 127
            else 46
            if r <= 223
            else 40
        )
        c = max(0, n - (len(H) - 2 - 30))
        d = 1663
        for g, cost in [
            (41, n * r + d),
            (29, (n if r == 1 else c) * r + d),
            (37, n * r + d),
        ]:
            assert (
                min(8 * (g * 1024 - cost) // 3 - 32768, 2 * (g * 2048 - cost) - 65536)
                - 32 * (2 * r - 1)
                >= 1024
            ), (r, n, g, cost)

        if r == 1:
            assert (8 * (108 - 2 - 13) - 2 * 12) // 3 - 32 >= 205
        elif r <= 63:
            assert 2 * (n - 13) * r - 32 * (2 * r - 1) >= 180
        else:
            assert 2 * (n * r - d) - 32 * (2 * r - 1) >= 256


def accounting():
    def u(n):
        return F(1, 2**n)

    fixed = 2 * 4000 * 48 * u(256) + 3 * 2 ** (33 + 9 * 32) * u(96 * 9)
    hankel = 4 * (u(205) + u(180) / (1 - u(74)) + 2048 * u(256))
    vars = 3000 * 45 * 3 * 2048 * u(1024)
    price = 2 * (
        fixed
        + 4096 * hankel
        + vars
        + 12 * 63 * 4096 * u(224)
        + 15 * 63 * u(256)
        + u(188)
    )
    print("extra cost except opening", float(price))
    assert price < u(160)


if __name__ == "__main__":
    opening()
    reserved()
    first()
    for i, b in enumerate(ORDER):
        for AB in CASES:
            response(b, i, AB)
    for i, b in enumerate(RAW):
        for AB in CASES:
            raw(b, i, AB)
    accounting()
    print("OK", len(CASES) * 12, len(CASES) * 14)
