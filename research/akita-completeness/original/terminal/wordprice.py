from math import comb, factorial, log, log2

from high4 import sqrt
from law import F, Q, exp, p, rr


def four(b, power):
    total = F(0)
    pi = F("3.14")
    for k in range(8):
        n = b**k
        for r in range(1, b):
            x = pi * F(min(r, b - r), b)
            s = x - x**3 / 6 + x**5 / 120 - x**7 / 5040
            if k == 0:
                u = F(99 * r, b)
                total += (1 + 15 * min(1, F(22, 7) * abs(u - round(u)))) / (
                    2 * s**power
                )
            else:
                h = 1 + (n.bit_length() - 2) * F(".694")
                first = F(b, r) * (1 + 15 * min(1, F(312 * r, n * b)))
                rem = h + 15 * min(h, F("6.1"))
                total += ((first + rem) / pi + 2 + F(8, n)) / s ** (power - 1)
    return total


k = (
    2
    * F("5.25")
    / 10**6
    / F("7.72715")
    * F("1.05")
    * (4 + F("1.05") + F("2.5") + F(".53") - F("1.25") * F(17, 256))
)
a1, a2 = four(16, 1), four(16, 2)


ENERGY_TILT = F(7, 10**6)


def price(n, theta, s=ENERGY_TILT, m=8, cap=20):
    wsum = n * k * 57 * 170
    ws2 = n * k * k * 57**2 * 112
    K = (k * 57 * 2 * F(15, 2) + s * 2 * F(85, 2)) / theta
    vs = F(sum((2 * i * i - 43) ** 2 for i in range(-8, 8)), 16 * 4)
    V = (170 * ws2 + 8 * vs * n * 416 * s * s + 8 * F("42.5") * 2 * wsum * s) / theta**2
    A = (wsum * a1 + s * 224 * n * a2) / theta
    z = [F(1), F(0)]
    for i in range(2, m + 1):
        z.append(
            sum(
                comb(i - 1, j - 1) * V * K ** (j - 2) * z[i - j]
                for j in range(2, i + 1)
            )
        )
    poly = [F(1, factorial(i)) for i in range(m)]
    poly.append(
        (exp(F(cap), True) - sum(c * cap**i for i, c in enumerate(poly))) / cap**m
    )
    cost = rr ** (128 * n) * sum(x * y for x, y in zip(poly, z))
    bias = F(9, Q) * sum(abs(x) * A**i for i, x in enumerate(poly))
    print(
        n,
        m,
        cap,
        *[
            round(float(x), 6)
            for x in (V, A, cost, bias, theta * log(float(cost + bias)))
        ],
    )
    return cost + bias


def ranks():
    for r in range(12):
        cols = [
            (64 * r + i) // 3
            for i in range(62)
            if (64 * r + i) % 3 == 0 and not 129 <= (64 * r + i) // 3 <= 140
        ]
        assert len(cols) >= (9 if r == 6 else 20) and all(
            not 129 <= c <= 140 for c in cols
        )
        for c in cols:
            assert any((256 * b + c - 16768) % 11 == 0 for b in range(66, 109))

    def t(r, j):
        return (r * 1024 + j - 15808) // 128

    assert t(29, 191) == 109 and t(23, 576) == 65
    assert t(16, 0) == 4 and t(22, 959) == 59
    for rcount, L in [(1, 9), (11, 20)]:
        n = L * 16
        total = 0
        for h in range(1, 9):
            count = (
                rcount * comb(128, h) * comb(26 * 128, 8 - h) * (p**h - 1) // (p - 1)
            )
            total += F(count, 8 ** (n - 9 + h))
        total *= F(257, 256) ** (L * 256) * F("1.05") * F("1.01")
        print("raw", n, -log2(total))
        assert total < F(1, 2**151)
    for n, b, alpha in [(192, 16, F(1))]:
        stalls = n - 8
        counts = comb(26 * 128, 8) * 26
        total = F(4 * counts, b**stalls) * alpha
        for j in range(1, 9):
            total /= 1 - F(1, b**j)
        assert total < F(1, 2**207)
        print("rank", n, -log2(total))


def rest(n, s):
    w = n * k * 57 * 170
    H = 60 * w + 340 * s * n * 224
    D = w * a1 + s * n * 224 * a2
    err = F(99, p) * H + F(9, Q) * D
    err2 = (F(99, p) * H) ** 2 + F(9, Q) * D * D
    assert err <= F(".000002") and err2 <= F("1e-10")
    l1 = sqrt(F(170) * n * k * k * 57**2 * 112)
    l2 = s * sqrt(3026 * n * 416)
    bound = rr * (l1 + l2) ** 2
    print(n, float(err), float(err2), float(bound))
    return bound


if __name__ == "__main__":
    assert __debug__
    ranks()
    assert a1 < 4066 and a2 < 8438
    assert exp(F(".694"), False) > 2 and exp(F("5.1"), False) > 156
    assert F(22, 7) / (6 * (1 - F(22, 7) ** 2 / 24)) < 1
    assert (3 + 2 * 31 * F(".694")) / F("3.14") + F(1, 4) < 15
    for n, theta, c, logup in [
        (26, F(".8"), 18, ".148"),
        (26, F(".8"), 20, ".162"),
        (19, F(".7"), 18, ".123"),
    ]:
        v = price(n, theta=theta, cap=c)
        assert v < exp(F(logup) / theta, False)
        sigma = rest(30 - n, F(7, 10**6))
        normal = (
            1
            + F(".000002") / (1 - theta)
            + F(".6") * (sigma + F("1e-10")) / (1 - theta) ** 2
        )
        print("rest", float(1 - theta) * log(normal))
        assert normal < exp(F(".091" if n == 26 else ".159") / (1 - theta), False)
    coeff = k * F(53, 105)
    variance = 24 * (coeff * 57 * sqrt(112) + F(7, 10**6) * sqrt(416)) ** 2
    assert variance < F(".001")
    print("binary", float(variance))
    assert F(1, 2**145) + F(1, 2**167) + F(1, 2**149) + exp(F(5), True) / exp(
        F(99), False
    ) + (1 + 268 + F("1.01") ** 2 * exp(F("6.5"), True)) / exp(F(99), False) < 1 / exp(
        F(92), True
    )
