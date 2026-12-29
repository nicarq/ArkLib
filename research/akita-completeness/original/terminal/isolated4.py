from e4 import bigexp

from terminal import F, Q, explow

assert __debug__


def exp(x):
    return F(bigexp(x), Q)


s, a = F(8, 10000), F(7, 10)
v = s * (1 + F(17, 1024)) / a
p = s * F(17, 16) / 1024 / (1 - a)
r = 2 * p * F(85, 4) * 4 * 31**2
assert r < 1
high = p * (12152 * F(85, 4) + 2 * 31**2 * 56) / (1 - r)
assert high < F("1.85")


def low(w):
    return max(
        sum(exp(v * w * max(i, 16 - i) ** 2) for i in range(k, 16, 2)) / 8
        for k in (0, 1)
    )


assert low(1) ** 32 * low(2) ** 96 < F(explow(F("40.04")), Q)
assert a * F("40.04") + (1 - a) * F("1.85") < s * 35730
assert F(2**32, 2**32 - 99) ** 38400 * 4096 < F(explow(9), Q)
assert 2**32 < F(explow(F("22.2")), Q)
assert s * 126250 == 101 and s * 27750 == F("22.2")


def upper(h, m, b, n, d):
    return (
        41664 + 9 * 344960 * h + 114688 * m + 58240 * b + 35730 * n + 126250 + 27750 * d
    )


for m in range(8, 14):
    d = (25033102 - upper(3, m, 192, 80, 0)) // 27750
    print(m, d, upper(3, m, 192, 80, d))
