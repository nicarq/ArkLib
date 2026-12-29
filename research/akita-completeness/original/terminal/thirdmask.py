from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import gcd

from jointquad import G, power, spectrum
from law import exp

assert __debug__
a = 10**9
assert exp(F(1), True) * a < 2718281829
assert (exp(F(1), True) + 1 / exp(F(1), False)) * a < 2 * 1543080635
assert (exp(F(2), True) + 1 / exp(F(2), False)) * a < 2 * 3762195692


def signed():
    assert 112 * G**1194 * (125 + G**872 + 1 / G**871) > 20


@cache
def transfer(seq):
    p, q, r, s = ([1] + [0] * 31, [0] * 32, [0] * 32, [1] + [0] * 31)
    assert seq.count(1) % 2 == 0
    for h in seq:
        u = 2718281829 if h == 1 else a
        m = 1543080635 if h == 1 else 3762195692
        for j in range(31, 0, -1):
            p[j], q[j] = p[j] + q[j], u * (a * p[j - 1] + m * q[j - 1])
            r[j], s[j] = r[j] + s[j], u * (a * r[j - 1] + m * s[j - 1])
        p[0] += q[0]
        r[0] += s[0]
        q[0] = s[0] = 0
    return [x + y for x, y in zip(p, s)]


def check():
    goal = exp(F(2 * 341 - 4 * 82 - 123), False)
    for lag in range(1, 128):
        if lag == 64:
            continue
        g = gcd(lag, 128)
        z = [1] + [0] * 31
        for j in range(g):
            seq = tuple(1 + ((j + i * lag) % 64 >= 16) for i in range(128 // g))
            y = transfer(seq)
            z = [sum(z[i] * y[k - i] for i in range(k + 1)) for k in range(32)]
        assert F(z[31], 2**98 * a**62) ** 11 < goal
    assert 2 * 128 * 127 < exp(F(11), False)


def four():
    v = spectrum(1)
    q = 0
    for h in product(range(1, 7), repeat=4):
        if sum(h) > 9:
            continue
        y = power(464 * sum((i - j) ** 2 for i, j in combinations(h, 2)) // 3)
        for k in h:
            y *= v[k]
        q += y
    q *= 20**2
    print("four small", float(q))
    assert q < 350000
    assert 350000 + 275616 < 567227 + 20**2 * v[1] ** 4


if __name__ == "__main__":
    signed()
    check()
    four()
