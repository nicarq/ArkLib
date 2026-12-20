from fractions import Fraction as F
from itertools import product

from monomial_graph import Q, q, squared_norm
from two_groups import round_up


def difference(values, point, h, k):
    x, y, z = point
    u, v = (x + h) % 3, (y + k) % 3
    return (values[u, v, z] - values[u, y, z] - values[x, v, z] + values[point]) % 3


def cancellations():
    points = list(product(range(3), repeat=3))
    steps = list(product(range(3), repeat=2))
    checked = violations = 0
    for coefficients in points:
        a, b, c = coefficients
        for values in points:
            f = {
                (x, y, z): values[(a * x + b * y + c * z) % 3] * (1 + x + y + z) % 3
                for x, y, z in points
            }
            errors = 0
            for h, k in steps:
                for x, y, z in points:
                    d = difference(f, (x, y, z), h, k)
                    e = difference(f, (x, y, (z + 1) % 3), h, k)
                    errors += d != e
            if coefficients.count(0) >= 2:
                assert errors == 0
                checked += 1
            elif coefficients == (1, 1, 0) and errors:
                violations += 1
    assert checked == 189 and violations == 18
    print("cancelled companions", checked, "shared-companion failures", violations)


def bound():
    points = list(product(range(3), repeat=3))
    steps = list(product(range(3), repeat=2))
    cases = strict = 0
    for u in points:
        digit = {(x, y, z): u[(x + y) % 3] for x, y, z in points}
        hits = sum(difference(digit, x, h, k) == 0 for x in points for h, k in steps)
        for (a, b, c), other in product(points, (0, 1)):
            counts = [0] * 3
            for x, y, z in points:
                phase = (
                    (a * x + b * y + z) * digit[x, y, z]
                    + c * x * x * (y + z)
                    + other * y * y * x
                    + other * z * z * y
                ) % 3
                counts[phase] += 1
            n, m, r = counts
            bias4 = (
                F(n * n + m * m + r * r - n * m - n * r - m * r, len(points) ** 2) ** 2
            )
            assert bias4 <= F(hits, len(points) * len(steps))
            cases += 1
            strict += bias4 < F(hits, len(points) * len(steps))
    assert cases == 1458 and 0 < strict < cases
    print("fourth-power checks", cases, "strict", strict)


def prices():
    moment = (
        squared_norm(16, 8, 99, False) * squared_norm(16, 8, 99, True) / (q**2 * Q**4)
    )
    collision = F(Q, q) ** 2 * round_up(moment) + F(Q**2 - q**2, q**2)
    for size in (128, 256):
        assert collision**size < F(1, 2 ** (4 * 98 * (size // 128)))
    old = 2 * 9 * 8 * 8 * 2048 * q
    siblings = 7 * 2 * 8
    fee = F(251, 250) * 10 * (F(48, 2**98) + F(2**94, 2**196))
    assert old + siblings < 2**54
    assert (old + siblings) * fee < F(1, 2**34)
    print(
        "two-group assignments",
        old,
        "sibling assignments",
        siblings,
        "joint fee below 2^-34",
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    cancellations()
    bound()
    prices()
