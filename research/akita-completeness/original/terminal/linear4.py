import sys
from math import comb, log
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1] / "l3"))

from certificate import P, cos_range
from high4 import F, Q, bigexp, sqrt, upper

from terminal import explow

assert __debug__


def exp(x):
    return F(bigexp(x), Q) if x >= 0 else F(Q, explow(-x))


def weights():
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
    g = [abs(w) + 2 * err for w in g]
    assert sum(g) <= A and sum(w * w for w in g) <= B
    assert (
        max(sum(g[i] for i in range(128) if (i + k) % 64 < 16) for k in range(64)) <= S
    )
    return g


A, B, S = map(F, [".014163", ".000001759", ".003562"])


def fluctuation(K, h):
    V = F(".138") + F(".000000057") * 682 * (2 * K - 682)
    sigma = 1024 * B * (sqrt(F(22)) * 15 / 16 + sqrt(2 * K * F(85, 4)) / 256) ** 2
    c = F(".52") * A
    y = 45 * c / h
    return upper(
        9 * sigma / (2 * (1 - h)) + 1024 * h * V * B * (exp(y) - 1 - y) / (c * c)
    )


def bias(s):
    G = F(".993612")
    u = 2 * F(".1612") * (A * G**682 + 341 * S * (G ** (682 - s) - G**682) / s)
    return upper(45 * 1024 * u)


if __name__ == "__main__":
    weights()
    rho = F(comb(128, 31), 2**98)
    c = F(3)
    bad = 128 * rho**11 * ((3 + c) / 4) ** 341 / c**171
    K = 2100
    V = F(".2625")
    t = (1 - F(11 * 128, K) * V) / (128 * V)
    assert t > 0
    bad += 64 * exp(-t * K) / (1 - 128 * V * t) ** 11
    R = F(comb(126, 31) + comb(123, 30), 2**98)
    assert R**19 < F("1.06") ** 2
    assert F(30, 252) * F(1, 2048) / F("1.02") >= F(".000055")
    assert (1 - F(".12") ** 2 / 2) ** -2 < F("1.02")
    assert F(".246") / (1 - F(".12") ** 2 / 6) ** 2 < F(".248")
    delta = F(".0045")
    assert F(1, 1024) + F("1.06") * F(".0032") <= delta
    assert 45 * 1024 * A * F("1.806") * F(".993612") ** (4 * 464) < F(".009")
    t0 = bias(170)
    t1 = bias(218)
    good = exp(9 * F(".248") * F("1.8") / 2 + fluctuation(K, F(".63")) + F(".009")) * (
        1 + t0 * sqrt(delta) + (exp(t0) - 1 - t0) * delta
    )
    exc = sqrt(bad) * exp(
        9 * V * F("1.8") + t1 + F(".009") + fluctuation(11 * 961, F(".71"))
    )
    print(
        "prices",
        float(t0),
        float(t1),
        float(fluctuation(K, F(".63"))),
        float(good),
        float(exc),
        log(float(good + exc)),
    )
    assert good + exc < F("87.36")
    total = (
        (1 + F("1.01") ** 2 * exp(F("1.8")) * F("87.36")) * exp(-99)
        + exp(-94)
        + F("1.01") * (exp(-100) + F(1, 2**155))
    )
    print("total", log(float(total)))
    assert total < 1 / exp(92)
