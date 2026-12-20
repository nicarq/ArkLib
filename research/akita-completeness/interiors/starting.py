from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from rank_tests import rank


def costs():
    q = 2**32 - 99
    for name, power, factor, count, size, bits in [
        ("aligned pair", 16, F(19, 25), 4096, 43 * 2**43, 98),
        ("interior and endpoint", 2, F(57, 100), 512, 28 * 1024 * q, 184),
        ("one endpoint", 32, F(4759, 10**6), 1024, 2, 246),
        ("one whole interior", 32, F(4759, 10**6), 2048, 7, 493),
    ]:
        assert size * 2 ** (bits * power) * factor**count < 1
        print(name, "mean bits", bits)


def partitions(n, minimum=1):
    if n == 0:
        yield ()
    for first in range(minimum, n + 1):
        for tail in partitions(n - first, first):
            yield (first, *tail)


def profiles():
    totals = Counter()
    for n in range(3, 10):
        for groups in partitions(n):
            m = len(groups)
            for r in range(3, m + 1):
                if 1 in groups:
                    for inside in range(7, m + 1):
                        left = n - inside
                        if left == 0:
                            continue
                        assert left <= 2
                        assert left + 1 < 7
                        if m >= inside + 2:
                            assert n == m and n == 9
                        totals["long line"] += 1
                    totals["singleton"] += 1
                    continue
                assert m <= 4
                for e in range(max(0, n - 7), 3):
                    for endpoints in product(*(range(min(e, v) + 1) for v in groups)):
                        if sum(endpoints) != e:
                            continue
                        if r == m:
                            assert min(groups) <= 2 or (
                                groups == (3, 3, 3) and max(endpoints) > 0
                            )
                            totals["independent"] += 1
                        elif any(v == 2 and u for v, u in zip(groups, endpoints)):
                            totals["endpoint pair"] += 1
                        else:
                            assert (
                                r == 3
                                and groups == (2, 2, 2, 3)
                                and endpoints == (0, 0, 0, 2)
                            )
                            totals["pairs and triple"] += 1
    assert len(totals) == 5
    print("integer profiles", dict(totals))


def projective_forms(p):
    return [
        v
        for v in product(range(p), repeat=3)
        if any(v) and next(t for t in v if t) == 1
    ]


def four_classes():
    p = 3
    checks = Counter()
    for lines in combinations(projective_forms(p), 4):
        if rank(lines, p) < 3:
            continue
        for i, t in enumerate(lines):
            others = lines[:i] + lines[i + 1 :]
            assert any(rank([t, a, b], p) == 3 for a, b in combinations(others, 2))
            if rank(others, p) < 3:
                checks["isolated"] += 1
                continue
            if any(rank(trip, p) < 3 for trip in combinations(lines, 3)):
                checks["other isolated"] += 1
                continue
            for a, b in combinations(others, 2):
                assert rank([a, b, t], p) == 3
            checks["any pair"] += 1
    print("four classes over F3", dict(checks))


def full_shift():
    p = 5
    rng = Random(176)
    samples = 0
    strict = 0
    for _ in range(300):
        f, g = [[rng.choice([-1, 1, -1j, 1j]) for _ in range(p)] for _ in range(2)]

        def energy(h):
            return [
                abs(sum(h[x] * h[(x + w) % p].conjugate() for x in range(p))) ** 2
                for w in range(p)
            ]

        for a in (-2, 2):
            direct = 0j
            for x, y, u, v, w in product(range(p), repeat=5):
                word = f[x] * g[y]
                first = f[(x + u) % p] * g[(y + v) % p]
                second = f[(x + w) % p] * g[(y + a * w) % p]
                last = f[(x + u + w) % p] * g[(y + v + a * w) % p]
                direct += word * (first * second).conjugate() * last
            low, high = energy(f), energy(g)
            rhs = sum(low[w] * high[a * w % p] for w in range(p))
            assert abs(direct - rhs) < 1e-8
            assert 0 <= rhs <= sum(low) * p**2 + 1e-8
            strict += int(rhs < sum(low) * p**2 - 1e-8)
            samples += 1
    assert strict > 500
    print("mixed second moments", samples, "strict low-only drops", strict)


if __name__ == "__main__":
    costs()
    profiles()
    four_classes()
    full_shift()
