from fractions import Fraction as F

from bridge import choices, local, low_rows

assert __debug__
q = 2**32 - 99
tau = F(28, 100)
m = 4
n = 256
rate = F(110, 10**6)
Jmax = 224 * 528 * F(31, 2)
y = 2 * F(9, 10) * rate * 10 / 1024
amplitude = 224 * 5952 * 96


def ex(x):
    assert 0 <= x <= 512
    return (1 - x / 2**16) ** (-(2**16))


def comparison():
    assert F(1, 2**15) < tau**8
    assert F(1025, 1024) * 256 * 224 * rate < 7
    assert ex(F(7)) < 2**11 and ex(344960 * rate) < 2**56
    assert y * Jmax < 4 and ex(F(4)) < 64
    assert 1 + y * amplitude + 64 * (amplitude / Jmax) ** 2 < 2**20
    grades = 256
    contexts = grades * 2 ** (9 * 128 + 129 * m)
    low = contexts * 2 ** (4096 * (1 + m) + m * 56) * (2**11 * tau**64) ** n
    rnd = contexts * 2**4096 * (2**21 * tau**62) ** n
    for x in (low, rnd):
        assert x < F(1, 2**1024)
    assert (low + rnd) * 2**128 < F(1, 2**800)
    assert 1 + F(1, 2**128) < F(2**32, q)
    print("two relative comparisons with excess 2^-128 outside 2^-800")


def covers():
    for size, rows in choices.items():
        k = 0
        for j in range(512):
            i = rows[j // 16] * 512 + j - 3312
            assert 0 <= i < 2400
            if (i // 8) % 10 >= 4:
                k += 1
        assert k == 512 - 16 * len(low_rows[size])
        assert k >= n
        print("covered high positions", size, k)
    assert 8 * sum(i % 10 >= 4 for i in range(234, 298)) == 320


def rank():
    for r in range(23, 29):
        J = set(range(36, 64)) if r == 23 else {j for j in range(8, 64) if j % 8 < 4}
        for b in [2, 3]:
            W, C = local(r, b, J)
            freeze = {(k + 8 * r + i) // 16 for k in [0, 240] for i in range(8)}
            assert len(freeze) == 2 and not freeze & W
            assert len(C - freeze) >= 108
    cost = 24951 + 2 * 128
    for s in (1, 2):
        assert (8 // s) * (25 * 1024 * s - cost) - 32 * 64 * s >= 1096
    assert 2 * 15**2 < q
    print("D2 retained on the six low pairs")


if __name__ == "__main__":
    comparison()
    covers()
    rank()
