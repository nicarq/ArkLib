from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import comb

Q = 1 << 32
q = Q - 99


def one_digit(d):
    count = 0
    total = 0
    for steps in combinations_with_replacement(range(9), d):
        m = d
        weight = 1 << sum(0 < h < 8 for h in steps)
        for h in set(steps):
            copies = steps.count(h)
            weight *= comb(m, copies)
            m -= copies
        values = list(range(16))
        for h in steps:
            values = [a - b for a, b in zip(values, values[h:] + values[:h])]
        count += weight * values.count(0)
        total += weight * 16
    assert total == 16 ** (d + 1)
    return F(count, total)


def cube_atom(d):
    p = one_digit(d)
    if d == 2:
        assert p == F(
            sum(i * i for i in range(1, 17)) + sum(i * i for i in range(1, 16)), 16**3
        )
        return (Q**3 * p**8) / q**3
    mass = 2 * sum(comb(d - 1, j) * (j + 1) for j in range(1, d))
    assert mass == 2 ** (d - 1) * (d + 1) - 2
    assert d * 99 < 16**3 and d < 16

    def bad(depth):
        a = 16 ** max(3, depth)
        return min(F(1), F(mass * a, Q) ** 2 / 2)

    result = p**7 + sum((p ** (k - 1) - p**k) * bad(k) for k in range(1, 8))
    return F(Q, q) ** (d + 1) * result


def verify():
    for d, deficit, bits in [
        (2, 1, 149),
        (3, 2, 160),
        (4, 3, 128),
        (5, 5, 126),
        (6, 11, 128),
    ]:
        bound = cube_atom(d)
        assert 2 * (30 * 2 ** (d - 1)) ** 2 < q
        assert bound ** (128 * deficit) * (1 << (bits * 2**d)) < 1
        assert bound ** (128 * deficit) * (1 << ((bits + 1) * 2**d)) >= 1
        print(
            "groups",
            d,
            "one digit",
            one_digit(d),
            "scalar upper",
            bound,
            "missing ranks",
            deficit,
            "bits",
            bits,
        )
    assert 10 * 2**94 * F(251, 250) * 2**28 < 2**126
    print("comparison cost with weights summing to one below 2^-28")


if __name__ == "__main__":
    verify()
