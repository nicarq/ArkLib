from fractions import Fraction as F
from math import isqrt

from energyS import D, G, L, base, pos
from law import exp

assert __debug__


def check():
    s = F(7, 10**6)
    z = 2 * s
    _, r = base(s)
    u = z * 128 + z * 2 * L * (1 + 2 * z * D / (1 - 4 * z * D))
    delta = (pos(u) - 1 - z * (128 + 2 * L)) / z
    high = 77 + delta + 224 * F(".054") ** 2 / F(".04")
    y = 4 * z * 8 * 67
    coeff = F("1.04") + 4 * z * (D + 4 * (pos(y) - 1 - y) / y**2)
    assert s * 512 * coeff / 65536 < r
    assert s * 1024 * high + F("1.188") + F(".02") < 2
    meanlow = 1024 * 224 * F(5, 4)
    meanhigh = 512 * F("1.04") * 17000**2 / 65536 + 1024 * 224 * 26 * F(".054") ** 2
    assert meanlow + meanhigh + 13200000 < 15900000
    assert F("13.155") - 36 * F("3.2") < -102
    f = F(341, 872)
    ell = (1 - f) * G**682 + f * G**464
    b = F(1, 12) + F(".102") * ell + F(".17") * G**1364
    b += 126 * F(".00011") + F(".00074") + 4 * F(".1612") ** 2 * 128 * ell**2
    assert b < F(".111")
    n, k = F("596.75"), 750
    slope = 2 * F(".000000057") * n
    V = F(".111") + slope * (k - n / 2)
    rate = F("42.5") / 65536
    h = F(".15")
    ratio = F(isqrt(V * 10**20 // (rate * k)) + 1, 10**10)
    a = F("23.2") * (1 + h)
    c = (256 * V + F("1.35")) * (1 + h)
    d = (1 + 1 / h) * ((1 + 1 / ratio) * V + (1 + ratio) * rate * k)
    dc = 256 * slope * (1 + h)
    dd = (1 + 1 / h) * ((1 + 1 / ratio) * slope + (1 + ratio) * rate)
    p = F(896 * 64 * 13, 8 * 10**12)
    for i, (x, dx) in enumerate([(a, 0), (c, dc), (d, dd)]):
        price = p * (2 * (a + c + d) - x)
        rise = p * (2 * (dc + dd) - dx)
        assert price < F("0.00001221" if i < 2 else "0.00001387")
        assert rise * 15900000 < F(".087")
        print(i, float(price), float(rise * 15900000))
    v = F(".006665")
    w1, w2, w3, w4 = map(F, [".012", ".002", ".014", ".032"])
    assert w1 + w2 + w3 + w4 == F(".06")
    assert v * F("12.21") < 7 * w1
    assert v * F("1.66") < 7 * w2
    assert v * F("13.87") < 7 * w3
    q = v * F(".087") / w4
    assert q * F("33.6") < 1
    mask = 1 + 64 * F("1.01") / exp(q * k, False) / (1 - q * F("33.6")) ** 11
    assert mask < exp(F("1.244"), False)
    price = v * (F("122.1") + F("0.00001387") * meanlow)
    price += w1 * F("1.158") + (w2 + w3) * 2 + w4 * F("1.244")
    assert price < 139 * v
    print(float(price / v))


if __name__ == "__main__":
    check()
