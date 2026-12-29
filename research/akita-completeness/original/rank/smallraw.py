from fractions import Fraction as F
from random import Random

from fullrank import where
from latest import J, P, Q, profile
from qproof import CASES, RAW

assert __debug__


def layout():
    assert {j for j in Q if j % 64 >= 60} <= J
    assert J == {124, 126, 127, 188, 189, 190, 191, 192, 194, 195, 252, 253}
    assert [988 + 8 * 110 - 64 * 29, 988 - 64 * 15] == [12, 28]
    assert [where(15, l) for l in range(60, 64)] == [32, 33, 34, 35]
    assert all(where(15, l) not in Q for l in range(60, 64))
    ends = [12]
    for n in [
        512 * 8,
        2048 * 8,
        1024 * 8,
        256 * 8,
        1024 * 32,
        256 * 32,
        2 * 128 * 8,
        2 * 128 * 32,
        2 * 64 * 8,
    ]:
        ends.append(ends[-1] + F(n, 2048))
    assert ends == [12, 14, 22, 26, 27, 43, 47, 48, 52, F(105, 2)]
    for b in RAW:
        for l in range(12 if b == 29 else 64):
            i = 64 * b + l - 988
            t = i // 8
            expected = None
            if 4 <= t < 60 or 65 <= t < 110:
                s = next(a for a in range(4) if 110 * a // 4 <= t < 110 * (a + 1) // 4)
                expected = i - 8 * (110 * s // 4)
            assert where(b, l) == expected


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
            if score(X, T) <= score(S, clean(S)) or profile(T, AB, X, 0) < 1024:
                continue
            S = X
            if score(S, T) >= 256:
                return score(S, T), profile(T, AB, S, 0)
    raise AssertionError((b, i, AB))


def reserved():
    Jb = {j for j in J if j < 216}
    assert len(Jb) == 10 and len({8 * u + j for j in Jb for u in [0, 27, 55, 82]}) == 40
    for j in Jb:
        for u in [0, 27, 55, 82]:
            t = u + j // 8
            assert 4 <= t < 60 or 65 <= t < 110
            assert (988 + 8 * u + j) // 64 != 15
            assert where(*divmod(988 + 8 * u + j, 64)) == j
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


def accounting():
    def u(n):
        return F(1, 2**n)

    fixed = 2 * 4000 * 48 * u(256) + 3 * 2 ** (33 + 9 * 32) * u(96 * 6)
    hankel = 4 * (u(186) + u(190) + 2048 * u(256))
    variables = 3000 * 45 * 3 * 2048 * u(1024)
    reserve = sum(
        8 * u(320 * r - 32 * ((5 * r if r < 256 else 2044) - 1)) for r in range(1, 257)
    )
    assert reserve < u(188)
    total = 2 * (fixed + 4096 * hankel + variables + 15 * 63 * u(256) + reserve)
    print("small-domain extra price", float(total))
    assert total < u(168)


def checks():
    layout()
    opening()
    reserved()
    assert sorted(RAW) == list(range(16, 30))
    assert len(CASES) == 35
    for i, b in enumerate(RAW):
        margins = [raw(b, i, AB) for AB in CASES]
        print(b, len(margins), min(a for a, _ in margins), min(c for _, c in margins))
    accounting()


if __name__ == "__main__":
    checks()
