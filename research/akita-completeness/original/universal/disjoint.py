from fractions import Fraction as F

from suffix import checkwindows, window

assert __debug__
C = set(range(32, 129)) | set(range(220, 254))
I = list(range(67, 109))


def natives(t, cells):
    return {(256 * t - 16768 + c) // 11 for c in cells}


def roots(A):
    return {(1408 * i + c) // 11 for c in A for i in range(8)}


def choose(t, n):
    order = sorted(
        natives(t, C),
        key=lambda g: sum((256 * t - 16768 + c) // 11 == g for c in C),
        reverse=True,
    )
    return set(sorted(C, key=lambda c: order.index((256 * t - 16768 + c) // 11))[:n])


def price():
    checkwindows()
    assert len(C) == 131 and len(I) == 42
    assert len(C) - 65 >= 16 + 42
    assert all(C <= window(t) for t in I)
    assert all(c // 2 <= 64 or c >= 220 for c in C)
    assert 2 * (8 * 35 - 511 // 256) - 32 * 9 >= 270
    assert 2 * (8 * 35 * 128 - 511) - 32 * 9 * 128 > 270
    assert (16 * (14 * 1024 - 2044) - 2 * 256 * 14) // 3 - 32768 >= 30000
    assert (8 * (14 * 2048 - 2044) - 4 * 256 * 14) // 3 - 65536 == 693
    assert (
        2 * (min(len(window(65)) - 65, len(window(109)) - 66) * 1024 - 2044) - 32768
        > 16000
    )
    assert 1024 * 2048 * 99 * 2 < 2**32
    p = lambda n: F(1, 2**n)
    assert 2 * 256 * 2 * p(270) + 84 * 2 * p(4096) + 3 * 42 * 2 * p(693) + 12 * p(
        16000
    ) + p(183) + p(606) < p(182)


def support():
    A = roots(range(704, 739))
    assert len(A) == 32
    for t in [65, 109, 66]:
        A |= natives(t, window(t))
    print("root, ends, anchor", len(A))
    D = set(A)
    for i, t in enumerate(I):
        D |= natives(t, choose(t, 81 + i))
    print("direct arbitrary F", len(D))
    R = set(range(32, 48))
    for t in I:
        A |= natives(t, R)
    print("common reserve only", len(A), "plus at most 84")
    for t in I:
        A |= natives(t, {48 + t - 67})
    print("common reserve and diagonal", len(A))


if __name__ == "__main__":
    price()
    support()
