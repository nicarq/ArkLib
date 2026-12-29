import sys
from fractions import Fraction as F
from functools import cache
from math import ceil, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "l3"))
from certificate import P, cos_range, sin_range

assert __debug__
G = F(".993612")


def rnd(x):
    return F(ceil(x * 10**32), 10**32)


def root(x):
    return F(isqrt(x * 10**24 // 1) + 1, 10**12)


def verify_letters():
    for k in range(1, 129):
        numerator = max(map(abs, sin_range(32 * k)))
        denominator = 16 * sin_range(2 * k)[0]
        assert denominator > 0 and F(numerator, denominator) <= G ** (
            k * k if k <= 18 else 216
        )


@cache
def power(i):
    return rnd(G**i)


@cache
def spectrum(n, l=0):
    def part(fun, k):
        s = [0, 0]
        for j in range(256):
            w = (2 * (j // 16) - 15) ** n * (2 * (j % 16) - 15) ** l
            a, b = fun(4 * k * j)
            s[0] += min(a * w, b * w)
            s[1] += max(a * w, b * w)
        return max(map(abs, s))

    v = [0] * 65
    for k in range(1, 256):
        if k % 16 or (l and k != 128):
            r = min(k % 128, 128 - k % 128)
            m = part(sin_range, k) ** 2 + part(cos_range, k) ** 2
            v[r] += F(isqrt(m) + 1, 256 * 2 ** (n + l) * P)
    return v


def check(gap, unique, P1, P2, P3):
    @cache
    def amp(n):
        return sum(spectrum(n)[j] * power(gap * (j * j - 1)) for j in range(1, 10))

    @cache
    def tail(powers):
        a = [F(1)] + [F(0)] * 10
        for n in powers:
            b = [F(0)] * 11
            for j, m in enumerate(spectrum(n)):
                if m:
                    p = m * power(unique * min(j * j, 54))
                    for h in range(11):
                        b[min(10, h + j)] += p * a[h]
            a = b
        return a[10]

    def two(a, b):
        return 2 ** (a + b - 2) * (amp(a) * amp(b) * P1 + 114**2 * tail((a, b)))

    def one(n):
        return sum(a * power(464 * min(j * j, 54)) for j, a in enumerate(spectrum(n)))

    K = F("21.25")
    M = (F("808.5625") + one(4)) * 4 * 112
    N = 4 * two(3, 1)
    R = 3 * (112**2 * (K**2 + 2 * K * one(2)) + two(2, 2))
    S = 6 * (
        112 * K * two(1, 1)
        + 2 * amp(2) * amp(1) ** 2 * P2 * root(P2)
        + 112 * 114**2 * tail((2, 1, 1))
    )
    T = amp(1) ** 4 * P3**2 + 114**4 * tail((1, 1, 1, 1))
    print(
        gap,
        unique,
        *[
            round(float(x))
            for x in [M, N, R, S, T, M + N + R + S + T, F(8, 3) * (M + N + R + S + T)]
        ],
    )
    return M + N + R + S + T


def mixed(gap, unique, P1):
    @cache
    def amp(n, l):
        return sum(spectrum(n, l)[j] * power(gap * (j * j - 1)) for j in range(1, 10))

    @cache
    def one(n, l):
        return sum(
            v * power(464 * min(j * j, 54)) for j, v in enumerate(spectrum(n, l))
        )

    @cache
    def tail(n, l, m, r):
        return sum(
            a * b * power(unique * (min(54, j * j) + min(54, k * k)))
            for j, a in enumerate(spectrum(n, l))
            if a
            for k, b in enumerate(spectrum(m, r))
            if b and j + k >= 10
        )

    def pair(n, l, m, r):
        return amp(n, l) * amp(m, r) * P1 + 114**2 * tail(n, l, m, r)

    K = F("21.25")
    single = one(2, 0)
    M = pair(1, 0, 1, 0)
    z = 112 * K * (112 * (K + single) + M)
    x = F(1, 4) * (114**2 * (112 * single + M) + 3 * 112 * 112 * K)
    q = 8 * pair(1, 2, 1, 0) + 448 * (K * K + one(2, 2))
    p = 4 * 114 * pair(1, 1, 1, 0) + 2 * 114**2 * one(2, 1) + 2 * 3 * 112 * K
    t = 8 * pair(1, 1, 1, 1)
    err = 114**4 * 15**2 * 79 * 28 * power(54 * unique)
    print(
        "mixed",
        *(
            round(float(i))
            for i in [single, M, z, x, q, p, t, err, z + x + q + p + t + err]
        ),
    )
    assert sum(spectrum(0, 1)) + F(1, 2) < 15
    assert sum(spectrum(0, 2)) + K < 59
    assert sum(spectrum(1)) < 28
    assert sum(spectrum(2)) + K < 79
    assert single < F("1.4") and M < 353
    assert z + x + q + p + t + err < 9200000


def shift():
    total = 0
    for f in range(1, 128, 2):
        c = 0
        for h in (sin_range, cos_range):
            a = b = 0
            for i in range(80):
                j = 1 if i < 16 or i >= 64 else 2
                l, r = h(4 * f * i)
                a += l * j
                b += r * j
            c += max(abs(a), abs(b)) ** 2
        total += root(F(c, 4 * P * P))
    assert total < 136


def variance():
    k = F("21.25")
    lo = 21 * 224
    near = 224 * (k - F("1.4")) - 2 * 353
    far = 224 * (k + F("1.4")) + 2 * 353
    lowfourth = 8 * (22 * 112) ** 2
    T = lowfourth + 70000000 + 8 * 9200000
    D = T - (lo + near) ** 2
    V = 22 * 224 + far + F("2.4") * 224

    def add(x):
        return 64 * x + 4 * 136 * root(x * V) + 4 * 3584 * V

    price = (
        2
        * (F(49, 16) * (1022 * add(D) + 2 * add(T)) + 1024 * F(3, 16) * add(T))
        / 10**12
    )
    assert price < 59
    print("low and middle", float(price), float(near), float(far))
    y = F("2.70") * 6 * 10**6 / 38
    R = (root(root(lowfourth)) + 16 * root(root(70000000))) / 256
    X4 = 3 * 224 * F("6.86") * 2816
    assert F("42.5") * 11 * 31**2 / 65536 < F("6.86")
    assert 64 * k * 11 * 12152 / 65536 < 2816
    shift = F(17, 256) ** 2 * 57**2 * 1024
    c = (root(root(X4)) + root(root(64 * R**4))) ** 4
    U2 = (root(2816) + 8 * R) ** 2
    q = 2 * F("3.25") * 1024 * c / 10**12
    d = 8 * F("3.25") * U2 / 10**12
    base = root(price) + root(q) + root(d * shift)
    alpha = F(".000008")
    value = base**2 / (1 - d / alpha)
    print(
        "high",
        float(q),
        float(d),
        float(shift),
        float(base),
        float(value),
        float(value + alpha * y),
    )
    assert d < alpha and value < 70


if __name__ == "__main__":
    verify_letters()
    shift()
    assert check(120, 70, 12, 15, 20) < 26250000
    mixed(120, 70, 12)
    variance()
