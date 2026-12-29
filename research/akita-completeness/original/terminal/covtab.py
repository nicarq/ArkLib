from fractions import Fraction as F
from functools import cache
from math import comb

import linear4
from certificate import P, exp_up
from earlier import coefficient

from terminal import Q, explow

assert __debug__


@cache
def ex(x):
    return F(exp_up(x), P)


def nm(n, m):
    coeff = []
    for r in map(F, ("1.4", "1.8", "2.3", "3", "4", "6", "8", "12", "14")):
        coeff.append(
            max((coefficient(h, r) / 2**98) ** 5 for h in (4, 8, 16, 32, 64, 128))
            / r**n
        )
    n0 = min(coeff)
    m0 = min(
        2 * (F(comb(128, 31), 2**98) * ((3 + r) / 4) ** 31) ** 5 / r**m
        for r in map(F, ("1.5", "2", "2.5", "3", "4", "5", "6", "8", "10", "12", "14"))
    )
    return min(F(1), n0 + m0)


def table(up):
    a = 993612 if up else 993480
    x = P
    ans = []
    for k in range(5001):
        ans.append(x)
        x = (a * x + 999999 * up) // 10**6
    return ans


gu = table(True)
gl = table(False)


def U(k):
    return gu[min(5000, k)]


def L(k):
    return gl[k] if k <= 5000 else 0


def X(m, n, c):
    r = 310 - m
    q = 2 * r
    a = min(c, 2 * n, r - 155 + n)
    x = U(q - 2 * a)
    v = 1000000 * (P // 1000) + 60000 * sum(U(h * h * r) for h in range(1, 8))
    v += (
        2
        * 2388**2
        * ((x - L(q) + U(q) - L(q + 2 * a)) if c <= r - 155 + n else x + U(q))
    )
    v += 2 * 30**2 * (x + 3 * U(q))
    amp = [0, 2418, 1224, 827, 628, 508, 429, 372]
    for h in range(1, 8):
        for l in range(max(2, h), 8):
            k = (h * h + l * l) * r
            d = max(16, (h + l) ** 2)
            z = 2 * h * l * a
            v += (
                (2 if h == l else 4)
                * amp[h]
                * amp[l]
                * (2 * U(k) + U(16 * k // d) + U((k - z) * 16 // d))
            )
    return F(v, 10**6 * P)


def moment(m, n, t):
    total = F(0)
    prev = F(1)
    for c in range(1, 2 * n + 1):
        p = min(F(1), 2 * ex(F(-((c + 1) ** 2), 8 * n))) if c < 2 * n else 0
        if p < prev:
            total += (prev - p) * ex(t * X(m, n, c))
        prev = p
    return total


def prices(t):
    total = F(0)
    prev = F(1)
    last = F(0)
    for m, n in [
        (54, 49),
        (57, 52),
        (60, 55),
        (65, 60),
        (70, 64),
        (78, 70),
        (86, 76),
        (95, 84),
        (105, 92),
        (115, 100),
        (122, 106),
        (130, 112),
    ]:
        p = nm(n + 1, m + 1) if n != 112 else F(0)
        assert p <= prev
        last = max(last, moment(m, n, t * F("1.265")))
        total += (prev - p) * last
        prev = p
    from math import log

    print(t, log(float(total)) / t)
    assert total * Q <= explow(t * (F(".511") if t == 6 else F(".580")))


if __name__ == "__main__":
    for t in [6, 8]:
        prices(t)


def other():
    h = F(".95")
    c = F("16.51") * linear4.A
    k = 1024 * h * (ex(3 * c / h) - 1 - 3 * c / h) / c**2
    assert k <= 6302
    assert k * linear4.A**2 < F("1.265")
    assert 41**2 * (F(".64") ** 21 + F(".64") ** 155) < F(".144")
    assert 41**2 * (F(".64") ** 43 + F(".64") ** 155) < F(".000008")
    d = k * ((53 + F(".75") + F(".144")) * linear4.B + F(".000008") * linear4.A**2)
    assert d < F(".598")
    assert F(993612, 993480) ** 360 > F(6520, 6388)
    assert max(
        (coefficient(i, F(14)) / 2**98) ** 5 / 14**113 for i in (4, 8, 16, 32, 64, 128)
    ) < F(1, 2**152)
    assert (coefficient(2, F(13)) / 2**98) ** 5 / 13**135 < F(1, 2**151)
    assert (F(comb(128, 31), 2**98) * F(17, 4) ** 31) ** 5 / 14**131 < F(1, 2**172)
    assert F("1.01") * (F(63, 2**152) + F(1, 2**151) + F(128, 2**172)) < F(1, 2**145)
    v = F(".2625")
    z = F(92160) * F(85, 4) / 256**2
    tr = 5 * z * 224 * linear4.B
    op = z * 128 * linear4.B
    for t, q in ((6, 1), (6, 2), (6, 3), (8, 4)):
        alpha = 1 - F(q, t)
        delta = alpha - 2 * q * v * op
        cost = (
            q * (d + (F(".511") if t == 6 else F(".580")))
            + (q * v * tr * alpha + F(".429")) / delta
        )
        assert delta > 0
        assert cost <= F(".429") + q * F(["1.212", "1.235", "1.274", "1.307"][q - 1])
        print(t, q, float(cost), float((cost - F(".429")) / q))


if __name__ == "__main__":
    other()


def check():
    from proxy import factor, price, weights

    d = weights(True)
    s = F(1)
    for k in list(range(24)) + [29]:
        s *= price(d, factor(k))
    from math import log

    print(log(float(s)))
    assert s * Q < explow(F("1.386"))
    exp = linear4.exp
    val = (
        exp(-99) * (1 + F("1.01") ** 2 * exp(F("6.5")) + 268) + exp(-94) + F(1, 2**145)
    )
    assert val < 1 / exp(92)


if __name__ == "__main__":
    check()
