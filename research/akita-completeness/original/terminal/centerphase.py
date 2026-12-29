from fractions import Fraction as F
from math import log

from linear4 import exp as high_exp
from maskaverage import B, weights
from phasegrid import R, exp, mul, power, up
from proxy import factor

from terminal import Q, explow

assert __debug__


def charge(delta, n, th):
    D = 1 - 3 * delta / th
    assert D > 0
    T = delta * n
    a = F("1.5") * T / D
    k = F(".515") + delta / (2 * th * D)
    return a, k


def size(n=11, m=7, qr=F(".09"), qt=F(".02"), center=True):
    u = 9 * F(".002287") * F(31, 64)
    v = 9 * F(85, 4) * 16 * 128 * B / 1024
    a, k = charge(u, 12, qr)
    b, l = charge(v, 8 * F(31, 64), qt)
    if not center:
        a, k, qr = 0, F(".515"), 0
    d = weights(True)
    z = F(0)
    H = 0
    for r in list(range(24)) + [29]:
        coef = k if r < 12 else l if 16 <= r < 24 else F(".515")
        x = sum(w * w for w in d) * 9 * factor(r) ** 2
        y = max(d) ** 2 * 9 * factor(r) ** 2 * coef
        H = max(H, exp(y))
        z += F(".246") * x * coef * exp(y)
    M = 31 * n - (31 * qr * (n - m) + 31 * qt * m)
    return a + b + z, H, M


from phasegrid import A


def specialprice(M, t, N=336):
    a = F(".257")
    b = F(1, 4)
    mass = [R]
    for _ in range(int(M)):
        out = [0] * (len(mass) + 2)
        for i, x in enumerate(mass):
            out[i] += mul(x, up(1 - b))
            out[i + 1] += mul(x, up(a * b))
            out[i + 2] += mul(x, up((1 - a) * b))
        mass = out
    u = F(t, N)
    rest = exp(u) - 1 - u - u * u / 2 - u**3 / 6
    result = 0
    for j, m in enumerate(mass):
        v = F(power(up(A), j), R)
        p = 1 + u * v + u**2 * (1 + v**4) / 4 + u**3 * v / 6 + rest
        result += mul(m, power(up(p), N))
    return F(result, R)


def check():
    assert 3 * max(weights(True)) < F(".093")
    assert F(1, 2) + F(".015") == F(".515")
    a = F(".4")
    r = 1 / (1 - a * a / 6) ** 2
    assert (r - 1) / (2 * a * a) + r * r / (4 * (1 - a * a * r)) <= F(".6")
    assert F(".6") * F(".15") ** 2 * F(10, 9) <= F(".015")
    assert F(".6") * F(".15") ** 2 * 10 <= 1
    assert F(".6") * a * a <= (1 - F(".093") / F(".15")) ** 2
    assert F(1, 2) <= (1 - F(".093") / a) ** 2
    assert 1 / (1 - F(".5") / 6) ** 2 < F("1.2")
    for i in range(100):
        x = F(i, 100)
        z = x + F(1, 100)
        assert 1 - 2 * z + F(2, 3) * x * x + F(52, 45) * x**3 > 0
    assert F(2, 3) + F(52, 45) > 1
    H = F("1.005")
    assert (1 + F(".246") * H / 3) ** 32 <= (1 + F(".257") / 3) ** 31
    ext = F("1.004") * F("1.05") * F("1.01") * F("1.000000005")
    for c, n, m, k in [
        (False, 10, 7, "5.952"),
        (False, 11, 8, "5.477"),
        (False, 12, 8, "5.150"),
        (True, 10, 7, "6.441"),
        (True, 11, 7, "5.953"),
        (True, 12, 8, "5.586"),
    ]:
        a, h, M = size(n, m, F(".1"), center=c)
        assert h <= H
        pr = specialprice(M, 40)
        assert Q * pr * ext < explow(F(k) - F("1.644") - a)
        print(c, n, m, float(M), float(a) + 1.644 + log(float(pr * ext)), k)
    total = high_exp(-99) * (1 + F("1.01") ** 2 * high_exp(F("6.5")) + 268)
    total += high_exp(-94) + F(1, 2**145) + F(1, 2**167) + F(1, 2**154)
    assert total < 1 / high_exp(92)


if __name__ == "__main__":
    check()
