from fractions import Fraction as F

import linear4
from certificate import P, cos_range

assert __debug__


def weights(vector=False):
    g = [F(0)] * 128
    err = 0
    coeff = F("3.5") * F(5, 8) * (4 * F(5, 8) + F("1.05") + 4 + F(".53") * 272 / 512)
    coeff /= (6 * F(5, 8) ** 2 + F("1.05") ** 2 + 4 + F(".53") ** 2) * 10**6
    m = [1] * 16 + [2] * 48 + [1] * 16
    for i in range(128):
        lo = sum(x * cos_range(4 * (i - j))[0] for j, x in enumerate(m))
        hi = sum(x * cos_range(4 * (i - j))[1] for j, x in enumerate(m))
        weight = -coeff * lo / (2 * P)
        err = max(err, coeff * (hi - lo) / (2 * P))
        a = 4 * (i % 16)
        j = i // 16 % 4
        if not j:
            g[a + i // 64 * 64] += weight
        elif i < 64:
            g[a + j] += weight
            g[a + 68 - j] += weight
        else:
            g[a + 64 + j] += weight
            g[a + 4 - j] -= weight
    y = [F(-x, 2) for x in m] + [0] * 48
    w = [
        4 * sum(v * (y[j - i] if j >= i else -y[j - i]) for j, v in enumerate(g))
        for i in range(128)
    ]
    err *= 4 * 2 * sum(map(abs, y))
    if vector:
        return [abs(v) + err for v in w]
    return sum((abs(v) + err) ** 2 for v in w)


q = 2**32 - 99
G = F("1.18125")
B = F(".000001759")
m2 = F(".072478661")


def moment(h, n, a=1):
    u = F(85, 4) * 16 * 128 * B / n
    t = G * h * a
    d = 1 - 2 * t * u
    assert d > 0
    return t * (m2 + 2 * u) / d + F(99 * 16 * n, q)


if __name__ == "__main__":
    linear4.weights()
    assert weights() <= m2
    assert 15808 == 15 * 1024 + 448 and 29888 == 29 * 1024 + 192
    assert (29888 - 15808 - 5 * 1024) == 140 * 64
    assert 15808 + 65 * 128 == 24128 <= 24 * 1024 and 29 * 1024 <= 29888
    assert F(2**32, q) ** (45 * 2048) < F("1.01")
    assert 5 * G * m2 <= F(".429")
    for h, n, a, b in [
        (F(35, 4), 64, 1, ".794"),
        (F(35, 4), 64, 2, "1.64"),
        (F(35, 4), 64, 4, "3.45"),
        (F(69, 8), 8, 1, "1.160"),
        (F(109, 8), 8, 1, "2.14"),
    ]:
        value = moment(h, n, a)
        print(h, n, a, float(value), b)
        assert value <= F(b)
