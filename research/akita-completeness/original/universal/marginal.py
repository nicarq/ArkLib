from fractions import Fraction as F
from math import comb, log2

assert __debug__
q = 2**32 - 99
D = 2048
rho = F(2**32, q)


def geometry():
    small = []
    for t in range(65, 109):
        x = max(0, 256 * t - 16768)
        y = 256 * (t + 1) - 16768
        left = (-x) % 11
        right = y % 11
        assert (
            left * right == 0
            or max(left, right) >= 4
            or sorted([left, right]) == [1, 2]
        )
        if 1 in (left, right):
            small.append(t)
            assert t > 65
        assert (left + right) % 11 == (y - x) % 11
    assert len(small) == 8
    assert q > 2**31
    for r in range(1, 24):
        assert 31 * 1024 * (r + 1) - 3 * D * (r + 2) > 44000
    assert 1024 > 2 * 256
    assert 7 * 3 * 256 + 2 * 256 == 5888
    err = F(8 * 2 * comb(D, 128) * q**128 * 8**256, 2**5888)
    assert 2 * 3 * D <= 31 * 1024
    assert (3 * 24 - 3) * 256 - 6 * D >= 2048
    assert rho ** (2 * D) < 2
    tail = F(2 * 44, 2**44000) + F(2 * 44 * 2, 2**2048)
    assert err + tail < F(1, 2**320)
    print("boundary slots", small, "exception bits", -log2(err + tail))


def conv(a, b):
    return [
        sum(comb(k, j) * a[j] * b[k - j] for j in range(k + 1)) for k in range(len(a))
    ]


def power(a, n):
    if n == 1:
        return a
    z = power(a, n // 2)
    v = conv(z, z)
    return conv(v, a) if n % 2 else v


def moment(m, words, planes):
    d = [sum((2 * x * x - 43) ** k for x in range(-8, 8)) for k in range(m + 1)]
    a = power(d, words * planes // 4)
    b = power([x * 2**k for k, x in enumerate(d)], 3 * words * planes // 4)
    y = conv(a, b)
    return F(y[m], (1 << (4 * words * planes + m)))


def upper(V, k, bits):
    x = 1
    while x**k < V * (1 << bits):
        x *= 2
    lo = 0
    while x > lo + 1:
        mid = (x + lo) // 2
        if mid**k < V * (1 << bits):
            lo = mid
        else:
            x = mid
    assert V * (1 << bits) <= x**k
    return x


def totals():
    k = 128
    v = moment(k, D, 8)
    mean = 224 * 16 * 172
    limit = 224 * 16 * 512
    a = upper(v, k, 152)
    print(
        "mean",
        mean,
        "sd",
        float(moment(2, D, 8)) ** 0.5,
        "deviation",
        a,
        "one",
        mean + a,
        "all",
        109 * (mean + a) + limit,
        "expected",
        109 * mean + limit,
    )
    assert F(109, 2**152) * rho**D + F(1, 2**320) < F(1, 2**140)
    assert 109 * (mean + a) + limit == 76735993
    assert mean + a == 687165
    print("per128", 4816 + upper(moment(k, 128, 1), k, 160))


if __name__ == "__main__":
    geometry()
    totals()
