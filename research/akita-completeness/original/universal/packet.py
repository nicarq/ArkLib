from fractions import Fraction as F

from disjoint import C, I, natives, window

assert __debug__


def start(t):
    if t == 65:
        return 150
    if t == 109:
        return 40
    return 32 + (16768 - 256 * t - 32) % 77


def J(t):
    return set(range(start(t), start(t) + 11))


def check():
    S = natives(66, window(66))
    assert len(S) == 21
    for t in [65, 109] + I:
        G = natives(t, J(t))
        assert len(G) == 1 and not G & S and J(t) <= window(t)
        S |= G
        if t in I:
            assert J(t) <= C and max(J(t)) < 129
    assert len(S) == 65
    print("isolated native rows", len(S))
    assert len({start(t) for t in I}) == 42
    for i, t in enumerate(I):
        pivots = {start(v) + 10 * int(start(v) > start(t)) for v in I[:i]}
        assert not pivots & J(t)
        assert len(pivots | J(t)) == 11 + i <= len(C) - 65
    for i in range(8):
        U = set()
        for t in I:
            A = {256 * t - 16768 + c - 1408 * i for c in J(t)}
            if min(A) >= 256 and max(A) < 1408:
                U |= A
        print(i, len(U))
        assert len(U) >= 44
    p = lambda n: F(1, 2**n)
    cost = F()
    for r in range(1, 257):
        rank = 8 * 44 * r - (511 * r // 256 if r < 128 else 511)
        bits = max(2 * rank, (8 * rank - 2 * 44 * r) // 3) - 32 * 16 * r
        assert bits >= 390
        cost += 2**16 * p(min(bits, 1000))
    assert 2 * cost < p(370)
    assert (16 * (9 * 1024 - 2044) - 2 * 9 * 256) // 3 - 32768 == 3946
    assert 2 * cost + 2 * 42**2 * 2 * p(4096) + 2 * 44 * 2 * p(3946) + p(183) + p(
        606
    ) < p(182)


if __name__ == "__main__":
    check()
