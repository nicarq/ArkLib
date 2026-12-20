from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import ceil, comb, factorial, prod
from pathlib import Path

BASE = Path(__file__).resolve().parent


def one_digit():
    hits = mass = 0
    for steps in combinations_with_replacement(range(9), 7):
        weight = factorial(7) // prod(factorial(v) for v in Counter(steps).values())
        weight *= 2 ** sum(s not in (0, 8) for s in steps)
        values = list(range(16))
        for s in steps:
            values = [x - y for x, y in zip(values, values[s:] + values[:s])]
        mass += weight
        hits += weight * sum(n**2 for n in Counter(values).values())
    assert mass == 16**7
    return F(hits, mass * 16**2)


def read():
    smaller = {}
    for line in (BASE.parent / "faces/faces.log").read_text().splitlines():
        d, n, m, _, pairs, _, _ = map(int, line.split())
        smaller[d] = (n, m, pairs)
    parsed = {}
    for line in (BASE / "eighth.log").read_text().splitlines():
        d, n, m, pairs, one = map(int, line.split())
        assert d not in parsed and 0 < pairs <= one < m * 256**2
        assert n == comb(128 + d - 1, d - 1) and m == 256 ** (d - 1)
        if d < 8:
            assert smaller[d] == (n, m, pairs)
        parsed[d] = F(pairs, m * 256**2), F(one, m * 256**2)
    assert list(parsed) == [4, 6, 8]
    return parsed[8]


def tails(arity):
    counts = [1]
    for _ in range(arity):
        counts = [sum(counts[max(0, j - 15) : j + 1]) for j in range(len(counts) + 15)]
    assert sum(counts) == 16**arity and counts == counts[::-1]
    return [F(sum(counts[16 * ell - arity :]), 16**arity) for ell in range(1, arity)]


def lift_costs(digit, grid):
    by_size = {}
    for j in range(1, 9):
        n = j + 1
        values = tails(n)
        for ell, tail in enumerate(values, start=1):
            target = 16 * ell - n
            fewer = sum(
                (-1) ** d * comb(n, d) * comb(target - 1 - 16 * d + n, n)
                for d in range((target - 1) // 16 + 1)
            )
            assert tail == 1 - F(fewer, 16**n)
        by_size[j] = tuple(min(digit, v) / digit for v in values)
    one = sum(comb(8, j) * sum(row) for j, row in by_size.items()) / grid
    two = F(0)
    for j, k in product(range(1, 9), repeat=2):
        choices = comb(8, j) * (comb(8, k) - int(j == k))
        two += choices * sum(min(a, b) for a, b in product(by_size[j], by_size[k]))
    two /= 2 * grid**2
    all_marks = [by_size[mask.bit_count()] for mask in range(1, 256)]
    assert one * grid == sum(map(sum, all_marks))
    check = sum(
        sum(min(a, b) for a, b in product(x, y))
        for m, x in enumerate(all_marks)
        for y in all_marks[:m]
    )
    assert check == two * grid**2
    return one, two


def estimate(pair, single):
    digit = one_digit()
    assert digit < F(52, 100)
    Q, B, A = 2**32, 16**5, 16**3
    q = Q - 99
    assert Q == A * B
    exceptional = sum(comb(8, j) * F(99 * j, B) ** (j + 1) for j in range(1, 9))
    markers = sum(comb(8, j) * F(j, A) for j in range(9))
    assert markers == F(1, 4)
    low = pair**2 * digit
    root = F(487, 1000)
    assert single < root**2
    for m in range(3, 7):
        assert low * sum(comb(m, j) for j in range(3, m + 1)) <= F(comb(m, 3), 35)
    assert comb(7, 3) == 35
    assert 99 * 8 < B // 16
    one, two = lift_costs(digit, A)
    assert one < markers and two < markers**2 / 2
    cost = low * (single + one * root + two)
    fee = markers**3 / (35 * 6)
    result = (exceptional + cost + fee) * F(Q, q) ** 9
    for label, value in [
        ("digit", digit),
        ("pair", pair),
        ("single", single),
        ("low", low),
        ("padding error", exceptional),
        ("one weight", one),
        ("two weight", two),
        ("zero to two", cost),
        ("three or more", fee),
        ("total", result),
    ]:
        print(label, "ceil trillionths", ceil(10**12 * value))
    assert ceil(10**12 * result) == 3147954053
    choices = 14 * sum(comb(2048, 2 * i) for i in (1, 2, 3))
    assert choices * result**3072 * 2 ** (256 * 99) < F(72, 100) ** 256


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    estimate(*read())
