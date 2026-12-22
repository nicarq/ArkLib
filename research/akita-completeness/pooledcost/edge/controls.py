from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

import colex as c
import cycles as m


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def count_prefix(n, k, r, required):
    if not r:
        return 0
    if r == choose(n, k):
        return choose(n - len(required), k - len(required))
    first = choose(n - 1, k)
    if n - 1 in required:
        return count_prefix(n - 1, k - 1, max(0, r - first), required - {n - 1})
    return count_prefix(n - 1, k, min(r, first), required) + count_prefix(
        n - 1, k - 1, max(0, r - first), required
    )


def counts(n, k, r, residues):
    if not r:
        return Counter()
    if r == choose(n, k):
        s = sum((i % 4) in residues for i in range(n))
        return Counter({j: choose(s, j) * choose(n - s, k - j) for j in range(k + 1)})
    first = choose(n - 1, k)
    delta = int((n - 1) % 4 in residues)
    out = counts(n - 1, k, min(first, r), residues)
    for j, v in counts(n - 1, k - 1, max(0, r - first), residues).items():
        out[j + delta] += v
    return out


def support_checks():
    tests = 0
    for d in range(1, 7):
        factors, eps, prices = c.profile(d)
        den = count_prefix(128, 31, c.SIZE, set(range(d)))
        for k in range(d + 1):
            a = d - k
            for tail in combinations(range(c.CUT, 128), k):
                est = prod(factors[i] for i in tail)
                cost = eps + sum(prices.get(e, 0) for e in combinations(tail, 2))
                for start in (0, c.CUT - a):
                    s = set(tail) | set(range(start, start + a))
                    num = count_prefix(128, 31, c.SIZE, s)
                    assert c.included(tuple(sorted(s))) == num
                    assert abs(F(num, den) - est) <= cost
                    tests += 1
    for mask in range(16):
        r = {i for i in range(4) if mask >> i & 1}
        assert counts(128, 31, c.SIZE, r) == Counter(dict(enumerate(c.histogram(r))))
    print(
        "independent binary recursion:",
        tests,
        "support endpoints and all 16 histograms",
    )


def pairings(ports):
    if not ports:
        yield ()
        return
    for i in range(1, len(ports)):
        if ports[0] // 2 == ports[i] // 2:
            continue
        for p in pairings(ports[1:i] + ports[i + 1 :]):
            yield ((ports[0] // 2, ports[i] // 2),) + p


def lengths(p):
    parts = [{i} for i in range(len(p))]
    for a, b in p:
        sets = [s for s in parts if a in s or b in s]
        parts = [s for s in parts if s not in sets] + [set.union(*sets)]
    return tuple(sorted((len(s) for s in parts), reverse=True))


def toy():
    vertices = tuple(range(5))
    support = sorted(combinations(vertices, 3), key=lambda s: sum(2**i for i in s))[:7]
    e = [[0 if i == j else (i + j + i * j) % 7 - 3 for i in vertices] for j in vertices]
    values = []
    for s in support:
        for signs in product((-1, 1), repeat=len(s)):
            values.append(
                sum(
                    e[s[i]][s[j]] * signs[i] * signs[j]
                    for i, j in combinations(range(len(s)), 2)
                )
            )
    for n in range(2, 7):
        cycles = Counter(lengths(p) for p in pairings(tuple(range(2 * n))))
        assert all(m.multiplicity(t) == count for t, count in cycles.items())
        total = 0
        for v in product(vertices, repeat=n):
            weight = sum(set(v) <= set(s) for s in support)
            if not weight:
                continue
            denom = prod(prod(range(1, 2 * k, 2)) for k in Counter(v).values())
            for t, count in cycles.items():
                term = count * weight * prod(e[v[i]][v[j]] for i, j in m.edges(t))
                total += F(term, denom)
        assert F(total, 2**n * len(support)) == F(
            sum(x**n for x in values), len(values)
        )
        print("toy sign sum equals cycle expansion for power", n, dict(cycles))


def pack(x):
    z = [0] * 128
    for k in range(16):
        z[k], z[64 + k] = x[4 * k], x[64 + 4 * k]
        for j in (1, 2, 3):
            a, b = x[4 * k + j], x[68 + 4 * k - j]
            z[k + 16 * j], z[k + 64 + 16 * (4 - j)] = a + b, b - a
    return z


def physical():
    for r in range(4):
        for x in ([-8] * 128, [i % 16 - 8 for i in range(128)]):
            u = sum(
                (2 - int(i % 4 == 0)) * x[i] ** 2
                for i in range(128)
                if (i // 4) % 4 == r
            )
            assert u == sum(v * v for v in pack(x)[r::4]) <= 3584
    a = [pack([(j * i + i * i + 2 * j) % 16 - 8 for i in range(128)]) for j in range(4)]

    def dot(x, y):
        return sum((2 - int(i % 4 == 0)) * v * w for i, (v, w) in enumerate(zip(x, y)))

    def rot(x, k):
        return [-v for v in x[len(x) - k :]] + x[: len(x) - k]

    rows = [rot(a[b], k) + rot(a[b + 1], k) for b in (0, 2) for k in range(128)]
    for i in range(256):
        e = sum(q * q for q in rows[i])
        diag = 2 * e - sum(q * q for q in rows[i][::4])
        assert dot(rows[i], rows[i]) == diag
        for j in range(256):
            u, v = 128 * (i // 128) + (i + 4) % 128, 128 * (j // 128) + (j + 4) % 128
            sign = (-1) ** (int(i % 128 >= 124) + int(j % 128 >= 124))
            assert dot(rows[i], rows[j]) == sign * dot(rows[u], rows[v])
    print("packing, diagonal and 65536 weighted signed rotation identities checked")


if __name__ == "__main__":
    support_checks()
    toy()
    physical()
