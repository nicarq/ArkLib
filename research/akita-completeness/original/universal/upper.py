from fractions import Fraction as F
from math import comb

assert __debug__
q = 2**32 - 99
D = 2048
rho = F(2**32, q)


def product(x, y):
    z = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i + j] += a * b
    return z


def geometry():
    assert pow(q, 128, 512) == 1 and pow(q, 64, 512) != 1
    assert 2 * 31**2 < q
    offset = 2816 + 22528 * 2 + 2816
    assert divmod(offset, D) == (24, 1536)
    for j in range(25, 56):
        slots = [divmod(j * D + 256 * k - offset, D) for k in range(8)]
        assert slots == [(j - 25, 256 * (2 + k)) for k in range(6)] + [
            (j - 24, 256 * k) for k in range(2)
        ]
    high = offset + 65536 + 8192
    assert divmod(high, D) == (60, 1536)
    assert 61 * D - high == 4 * 128
    bits = high + 2 * 1408
    assert divmod(bits, D) == (62, 256)
    assert 63 * D - bits == 14 * 128
    assert 64 * D - bits == 30 * 128
    for i in list(range(25, 56)) + [61, 63]:
        j = i + 8
        assert 32 <= j <= 71 and j + 120 == 128 + i
        p = 75 + (j - 75) % 11
        assert 75 <= p <= 85 and p + 120 >= 195
        assert p + 120 < 216 and j + 120 < 216
    for d in range(1, 128):
        assert D - 1 - d >= 1920
    print(
        "31 consecutive bit slots and two auxiliary slots, final high chunk length",
        D - 1 - 1920,
    )


def probability():
    def balanced(k):
        return [comb(k, i) * comb(i, i // 2) if i % 2 == 0 else 0 for i in range(k + 1)]

    count = [comb(8, i) * 2**i for i in range(9)]
    for _ in range(15):
        count = product(count, product(balanced(2), balanced(6)))
    blind = F(count[31], 1 << 129)
    assert blind < F(1, 2**38)
    seed = F(1, 2**512)
    early = F(1, q**D)
    large = seed + F((D - 1) ** 10, 1 << (29 * 10))
    one = seed + 2 * F(1, 2**29) + (D - 1) * F(3, 8) ** 29
    both = seed + F(1, 2**58)
    assert one < F(1, 2**27)
    assert both < F(1, 2**57)
    assert large < F(1, 2**179)
    assert blind + rho**256 * one < F(1, 2**26)
    assert rho**256 * both < F(1, 2**57)

    def first(d):
        return F(127**d, 2 ** (62 * d))

    assert (1 + q * first(1) + q * q * first(2)) < F(1001, 1000)
    assert F(1, 2**256) + first(3) < F(1, 2**164)
    assert (5 * rho / 4) ** 127 * rho**128 < 2**42
    structural = F(2 ** (256 + 42 + 6), 2 ** (4 * 119))
    assert structural < F(1, 2**171)
    fail = early + rho**256 * (
        large + F(1, 2**256) + first(3) + F(1001, 1000) * structural
    )
    assert fail < F(1, 2**163)
    print(
        "blind",
        float(blind),
        "endpoint and common-root price",
        float(one),
        "large defect",
        float(fail),
    )


def symbolic():
    for j in range(128):
        m = [int(i == j) for i in range(128)]
        s = product(m, [int(i % 16 == 0) for i in range(113)])
        b = product(m, [int(i in (96, 112)) for i in range(113)])

        def red(v):
            return [v[i] - (v[i + 128] if i + 128 < len(v) else 0) for i in range(128)]

        s = red(s)
        b = red(b)
        assert s[112:] == [sum(m[i::16]) for i in range(16)]
        assert b[112:] == [m[i] + m[i + 16] for i in range(16)]
        yplus = [1] + [0] * 15 + [1]
        yminus = [1] + [0] * 15 + [-1]
        lhs = [0] * 32 + [2 * v for v in b]
        for i, v in enumerate(product(product(yplus, yminus), s)):
            lhs[i] += v
        h = [2 * m[i] - s[112 + i] for i in range(16)] + [
            2 * b[112 + i] - s[112 + i] for i in range(16)
        ]
        assert lhs == h + [0] * 96 + h
    print("polynomial identity on every stride-16 basis vector")


if __name__ == "__main__":
    geometry()
    symbolic()
    probability()
