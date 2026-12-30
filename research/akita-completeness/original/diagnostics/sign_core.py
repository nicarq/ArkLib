from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil, comb

assert __debug__
_UNIT = 512 * 511 * 2**150


def _cylinder_cost():
    left = 2**98
    sizes = {}
    for k in range(31, 0, -1):
        if not left:
            break
        n = max(j for j in range(129) if comb(j, k) <= left)
        assert n >= 2 * k
        sizes[k] = comb(n, k)
        left -= sizes[k]
    assert left == 0
    ways = Counter({0: 1})
    for _ in range(30):
        new = Counter()
        for d, count in ways.items():
            for k, w in sizes.items():
                new[d + k] += w * count
        ways = new
    assert ways.total() == 2**2940
    return Fraction(_UNIT * sum(w for i, w in ways.items() if i < 855), ways.total())


def _polynomial(n, degree):
    return Fraction(_UNIT * sum(comb(n, i) for i in range(degree + 1)), 2**n)


def _distance(n, a):
    b = 2 ** (n // 2 - 1) + sum(comb(n, i) for i in range(0, a, 2))
    for k in range(n + 1):
        sums = [b, b]
        prev, cur = 0, 1
        for i in range(1, n + 1):
            num = (n - 2 * k) * cur - (n - i + 2) * prev
            assert num % i == 0
            prev, cur = cur, num // i
            if a <= i <= n - a and i % 2 == 0:
                sums[(i % 4) // 2] += cur
        assert min(sums) >= (2 ** (n - 2) if k == 0 else 0)
    required = 2 ** (n - 174)
    return Fraction(_UNIT * 8 * (b + 2 * (required - 1)), 2**n)


def _budget():
    fees = [_cylinder_cost(), _polynomial(1785, 578)]
    for n, degree, h, a in ((930, 240, 27, 240), (854, 211, 28, 212)):
        fees.extend((_polynomial(n, degree), Fraction(8 * _UNIT, comb(n, h)), _distance(n, a)))
    bounds = [ceil(1000 * x) for x in fees]
    print("thousandths", bounds, sum(bounds))
    assert sum(bounds) < 5000


def _small():
    odd = [sum(1 << i for i in range(16) if (a & i).bit_count() % 2) for a in range(16)]
    linear = odd + [65535 ^ y for y in odd]
    rows = [
        (1 << (i ^ 1) | 1 << (i ^ 2), 1 << (i ^ 4) | 1 << (i ^ 8),
         sum(1 << j for j in range(16) if (i ^ j).bit_count() == 2))
        for i in range(16)
    ]
    fixed = [0] * 65536
    rounds = [0] * 65536
    for mask in range(1, 65536):
        isolated = {mask & y for y in linear if (mask & y).bit_count() == 1}
        bad = [1 << i for i, row in enumerate(rows)
               if mask >> i & 1 and (1 << i in isolated or any(mask & r == 0 for r in row))]
        if not bad:
            fixed[mask] = mask
            continue
        fixed[mask] = fixed[mask ^ sum(bad)]
        assert all(fixed[mask ^ b] == fixed[mask] for b in bad)
        rounds[mask] = 1 + rounds[mask ^ sum(bad)]
    print("subsets, distinct cores, maximum rounds", len(fixed), len(set(fixed)), max(rounds))
    assert max(rounds) == 4 and len(set(fixed)) == 2898
    for stable in set(fixed) - {0}:
        assert stable.bit_count() >= 4
        for test in linear:
            surviving = stable & test
            assert not surviving or surviving.bit_count() >= 2
    edge_empty = sum(not (fixed[x] or fixed[65535 ^ x]) for x in range(65536))
    print("empty for both edges at constant total cost", edge_empty)
    assert edge_empty == 13270 and fixed[65535] == 65535


def _residues():
    def degree(values):
        for j in range(4):
            for i in range(16):
                if i >> j & 1:
                    values[i] ^= values[i ^ (1 << j)]
        return max((i.bit_count() for i, v in enumerate(values) if v), default=0)

    trials = 0
    for taps in product(range(-2, 3), repeat=4):
        raw = []
        for x in range(16):
            y = 0
            for j in (0, 2):
                u, v = x >> j & 1, x >> (j + 1) & 1
                value = taps[j + v] * (1 - 2 * u)
                assert value == taps[j] * (1 - u - (u ^ v)) + taps[j + 1] * ((u ^ v) - u)
                y += value
            raw.append(y)
        for m in (2, 4):
            for a in range(m):
                assert degree([int(y % m == a) for y in raw]) < m
                trials += 1
    print("residue indicators", trials)
    assert trials == 3750


if __name__ == "__main__":
    _budget()
    _small()
    _residues()
