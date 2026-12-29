from fractions import Fraction as F
from math import ceil

import linear4
from certificate import P, exp_up
from earlier import abs_hat
from maskaverage import weights
from proxy import factor

from terminal import Q, explow

assert __debug__
R = 10**36


def up(x):
    return ceil(x * R)


def mul(x, y):
    return (x * y + R - 1) // R


def power(x, n):
    out = R
    while n:
        if n % 2:
            out = mul(out, x)
        n //= 2
        x = mul(x, x)
    return out


def exp(x):
    return F(exp_up(x), P)


A = F(".9747")
a = F(".257")
b = F(".247")


def check():
    G = F(".993612")
    cost = F(0)
    for h, u in enumerate(map(F, ("2.388", "1.224", ".827")), 1):
        cost += (
            6
            * 1024
            * u
            * (
                linear4.A * G ** (310 * h * h)
                + F(155, 130) * linear4.S * (G ** (180 * h * h) - G ** (310 * h * h))
            )
        )
    assert cost < 40
    y = 3 * max(weights(True))
    H = 1 / (1 - y * y / 2)
    assert b * 4 * H * H <= 1
    assert 1 - F(1, 2) * y * y > 0
    assert (1 + F(".246") * H * b / (1 - b)) ** 32 <= (1 + a * b / (1 - b)) ** 31
    bound = sum(w * w for w in weights(True)) * sum(
        factor(k) ** 2 for k in list(range(24)) + [29]
    )
    assert F(".246") * F(9, 2) * H * bound < F("1.424")
    for h in range(1, 4):
        for m in (1, 2, 3):
            for l in (1, 2):
                assert abs_hat([1] * 16, 2 * h * m * l) <= A ** (
                    l * l * (4 if m == 2 else 1)
                )
    assert all(
        sum(int((k // 16) % 3 == phase) for k in range(1024)) >= 336
        for phase in range(3)
    )
    assert F(2**32, 2**32 - 99) ** (65 * 2048) < F("1.004")


def price(n, t, N=336, same=1):
    assert 0 <= same <= 1
    mass = [R]
    for _ in range(31 * n):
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
        second = same * (1 + v**4) / 2 + (1 - same) * v**2
        p = 1 + u * v + u**2 * second / 2 + u**3 * v / 6 + rest
        result += mul(m, power(up(p), N))
    return F(result, R)


if __name__ == "__main__":
    from math import log

    check()
    external = F("1.004") * F("1.05") * F("1.01") * F("1.000000005")
    for n, v, k in [
        (10, "2.729", "5.861"),
        (11, "2.265", "5.397"),
        (12, "1.945", "5.077"),
    ]:
        r = price(n, 40)
        assert r * Q < explow(F(v))
        base = F("1.641") + F("1.424") + F(".003")
        assert external * Q < explow(F(k) - F(v) - base)
        print(n, log(float(r)), float(base) + log(float(r * external)), k)
    for k in range(1024):
        ids = [(1024 * r + k - 15808) // 128 for r in range(16, 24)]
        assert all(4 <= i < 69 for i in ids)
        assert sum(i < 60 or i >= 65 for i in ids) >= 7
        rows = [r for r in range(12) if (64 * r + k // 16) % 3 == 0]
        assert len(rows) == 4 and len(set(rows) - {6}) >= 3
    total = linear4.exp(-99) * (1 + F("1.01") ** 2 * linear4.exp(F("6.5")) + 268)
    total += linear4.exp(-94) + F(1, 2**145) + F(1, 2**167)
    assert total < 1 / linear4.exp(92)
