from fractions import Fraction as F

from beyond import Hs

assert __debug__
J = {4, 12, 19, 20, 27, 28, 31, 35, 36, 39, 43, 44, 46, 47, 49, 51, 52, 58, 59}
ORDER = [15, 22, 16, 17, 18, 19, 20, 21]


def plan(C, r, b, h, S):
    opts = []
    for j in range(1024):
        p = 1024 * r + j - 15808
        w = 1024 * b + j
        if p // 128 not in S or w not in C:
            continue
        o = {1024 * i + j for i in range(b)} & C
        if p // 128 < 55:
            a = p - 128 * (0 if p // 128 < 27 else 27)
            o |= {a, a ^ 1} & C
        opts.append((len(o), w, o))
    W = set()
    R = set()
    for _, w, o in sorted(opts):
        if o & W or w in R or w in o:
            continue
        W.add(w)
        R |= o
        if len(W) == 21 + 2 * h:
            assert W.isdisjoint(R)
            return C - (R | W), W, R
    raise AssertionError((r, b, h, len(W)))


def checks(S):
    assert S <= set(range(61))
    for C in Hs:
        L = [
            j
            for j in range(512, 3456, 2)
            if {j, j + 1} <= C and {j // 128, 27 + j // 128} <= S
        ]
        assert len(L) >= 80
        yield C - {j + i for j in L[:80] for i in (0, 1)}
        for h in range(32):
            r, b = ORDER[h // 4], h % 4
            D, W, _R = plan(C, r, b, h, S)
            for s in (1, 2):
                assert (8 // s) * (64 * s * len(W) - 1022 - 128 * h) - 2048 * s >= 528
            yield D


def price():
    p = lambda n: F(1, 2**n)
    assert len(J) == 19
    sets = list(checks(J))
    assert len(sets) == 924 and min(map(len, sets)) >= 1850
    assert 110 * 2048 + 511 + 2047 + 511 + 60 * 128 < 1844 * 128
    assert 4 * 80 - 4 * 32 == 192
    assert F(2**32, 2**32 - 99) ** (61 * 2048) < 2
    assert 2 * 28 * 16 * p(192) / (1 - p(192)) + 2 * 896 * 3 * p(528) + p(175) + p(
        1000
    ) < p(174)
    print(
        "pre-F checks",
        len(sets),
        "distinct",
        len(set(map(frozenset, sets))),
        "smallest",
        min(map(len, sets)),
    )


if __name__ == "__main__":
    price()
