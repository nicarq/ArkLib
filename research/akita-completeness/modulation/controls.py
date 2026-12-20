from collections import Counter
from itertools import combinations
from random import Random

Q = 1 << 32
q = Q - 99
sigma = 983270775


def counts_from_matrix(x, n, final):
    a, b = 1, 0
    for i in range(n):
        j = x >> (4 * i) & 15
        a, b = a * (16 - j) ** 2 + b * (15 - j) ** 2, a * j * j + b * (j + 1) ** 2
    return (a, b)[final]


def digit(z, j):
    return z >> (4 * j) & 15


def check_branches():
    for n in (2, 3):
        full = 16**n
        field = full - 99
        shifts = (
            range(1, field)
            if n == 2
            else [
                1,
                15,
                16,
                17,
                98,
                99,
                255,
                256,
                257,
                field // 2,
                field - 99,
                field - 1,
            ]
        )
        for t in shifts:
            paths = Counter()
            for z in range(full):
                for s, r in ((t, 0), (t + 99, 1)):
                    if (z + s) // full != r:
                        continue
                    y = (z + s) % full
                    w = tuple(digit(y, j) - digit(z, j) for j in range(n))
                    paths[w] += 1
            expected = counts_from_matrix(t, n, 0) + counts_from_matrix(t + 99, n, 1)
            assert sum(v * v for v in paths.values()) == expected
            assert sum(paths.values()) == field + 198
            assert expected == counts_from_matrix(field - t, n, 0) + counts_from_matrix(
                full - t, n, 1
            )


def error(z, j, k, s):
    w = (z - 99 + s * k * 16**j) % q + 99
    return tuple(digit(w, i) - digit(z, i) - (s * k if i == j else 0) for i in range(8))


def proportional(a, b):
    i = next(i for i in range(8) if a[i])
    return all(a[i] * b[j] == b[i] * a[j] for j in range(8))


def check_carries():
    rng = Random(108)
    addresses = {rng.randrange(99, Q) for _ in range(5000)}
    for k in [1, 2]:
        for j in range(8):
            for z in [99, Q - 1, 99 + k * 16**j, k * 16**j, Q - k * 16**j]:
                addresses.update(range(max(99, z - 105), min(Q, z + 106)))
    for k in [1, 2]:
        for z in addresses:
            failures = {}
            for j in range(8):
                for s in [-1, 1]:
                    w = error(z, j, k, s)
                    bad = not 0 <= digit(z, j) + s * k < 16
                    if bad:
                        assert any(w)
                        assert j not in failures
                        failures[j] = w
                    elif any(w):
                        assert s < 0 and k * 16**j <= z < 99 + k * 16**j
            for j, l in combinations(failures, 2):
                if proportional(failures[j], failures[l]):
                    assert (z - 99 + k * 16**j) % q + 99 >= k * 16**j
                    assert z >= Q - 99


def check_layout():
    ratios = {sign * pow(16, d, q) % q for sign in (-1, 1) for d in range(-4, 5)}
    ratios.update(
        sign * pow(2, p, q) * pow(16, d, q) % q
        for sign in (-1, 1)
        for p in (-1, 1)
        for d in range(-1, 2)
    )
    assert len(ratios) == 30
    assert (sigma * sigma + 1) % q == 0
    for m in range(4, 9):
        steps = [s * 16**j for s in (-1, 1) for j in range(m)]
        weights = Counter(abs(a + b) for a in steps for b in steps)
        assert weights.pop(0) == 2 * m
        assert len(weights) == m * m
        assert sum(weights.values()) == 2 * m * (2 * m - 1)
        for i in range(m):
            assert weights[2 * 16**i] == 2
            for j in range(i):
                assert weights[16**i - 16**j] == weights[16**i + 16**j] == 4
    for x in [1, 2, q - 1, q - 2, *range(1, q, q // 3000)]:
        y = 99 * x % q
        bits = ((x + 99 * x // q) << 32) + (y + 99 * y // q)
        assert bits == x * (1 << 64) // q
        for j in range(8):
            assert (bits >> (64 - 18 - 4 * j)) % 2**18 == ((x * 16**j) % q) * 2**18 // q


check_branches()
check_carries()
check_layout()
print(
    "Checked small-grid carry counts, signed digit exceptions, 30 ratios, shift multiplicities and the 64-bit cell formula."
)
