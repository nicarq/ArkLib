from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product

from auditspan import readout
from parity import kraw
from quartic import MASKS, patterns

assert __debug__


def geometry():
    rows = []
    for i in range(128):
        j, k = divmod(i, 16)
        a, b = 4 * k + j, 4 * k + 64 + 4 - j
        row = (
            [(a, 1)]
            if j == 0
            else [(4 * k + 64, 1)]
            if j == 4
            else [(a, 1), (b, 1)]
            if j < 4
            else [(4 * k + 8 - j, -1), (4 * k + 64 + j - 4, 1)]
        )
        assert sum(2**x for x, y in row) == readout(i)
        rows.append(row)
    for r in (1, 2):
        terms = Counter()
        for row in product(rows, repeat=r):
            for signs in product((-1, 1), repeat=r - 1):
                x = [0] * 128
                for z, s in zip(row, (1, *signs), strict=True):
                    for i, y in z:
                        x[i] += y * s
                key = tuple(
                    sorted(
                        q
                        for j in range(16)
                        if (
                            q := tuple(
                                (t, (x[16 * t + j] + 1) % 4 - 1)
                                for t in range(8)
                                if x[16 * t + j] % 4
                            )
                        )
                    )
                )
                terms[key] += 1
        assert terms == patterns(r)
    return rows


def trace(rows):
    sigma = sum((2 * i + 1) ** 2 for i in range(-8, 8)) // 16
    kappa = sum((2 * i + 1) ** 4 for i in range(-8, 8)) // 16 - 3 * sigma**2
    assert sigma == 85 and kappa < 0
    result = 0
    for d in range(128):
        q = Counter()
        for i in range(128):
            for a, x in rows[i]:
                for b, y in rows[(i + d) % 128]:
                    q[a, b] += x * y * (1 if i + d < 128 else -1)
        diag = sum(q[i, i] for i in range(128))
        diag_sq = sum(q[i, i] ** 2 for i in range(128))
        h = [0] * 128
        for (a, b), v in q.items():
            h[a] += v
            h[b] += v
        mean = sum(q.values()) + sigma * diag
        result += (
            mean**2
            + sigma * sum(v * v for v in h)
            + sigma**2 * sum(v * (v + q[b, a]) for (a, b), v in q.items())
            + kappa * diag_sq
        )
    assert F(result, 16) * F(2**32, 2**32 - 99) ** 128 <= (854 * 8) ** 2
    print("T1 grid spectral square", F(result, 16))


def cosmean(terms):
    a, b = 1, 0
    for c in terms.values():
        x, y = [(2, 0), (1, 1), (0, 0), (1, -1)][c % 4]
        a, b = x * a - y * b, y * a + x * b
    return F(a, 1 << len(terms))


def bits(w, j):
    return Counter(
        {(l, j + t): c for l, taps in enumerate(w) for t, c in taps if 0 <= t + j < 16}
    )


def coefficient(w, slots):
    v = F(0)
    for i, j in combinations(slots, 2):
        for s in [1, -1]:
            a = bits(w, i)
            for k, c in bits(w, j).items():
                a[k] += s * c
            v += cosmean(a) / 2
    return v


def read_both(w):
    tr = []
    for g in range(-7, 16):
        tr.append([(g + t, c) for t, c in w[0] if 0 <= g + t < 16])
    q = Counter()
    for n in range(2**16):
        vals = [sum(c * (n >> t & 1) for t, c in taps) % 4 for taps in tr]
        q[vals.count(0), vals.count(2)] += 1
    return [
        sum(p * kraw(u + k, j, k) if j <= u + k else 0 for (u, k), p in q.items())
        for j in range(24)
    ]


def polynomials():
    words = sorted(set(patterns(1)) | set(patterns(2)))
    total = quad = sep = all_bits = 0
    with open("project.out") as f:
        for i, w in enumerate(words):
            mean = [cosmean(bits(w, g)) for g in range(-7, 16)]
            for mask in MASKS:
                t, m, *z = map(int, next(f).split())
                assert t == i and m == mask and z[0] == 2 ** (16 * len(w))
                positions = [j for j in range(23) if m >> j & 1]
                if not positions:
                    assert len(z) == 1
                    continue
                assert z[1] == sum(mean[j] for j in positions) * z[0]
                total += 1
                if total % 101 == 0 and len(positions) >= 2:
                    assert z[2] == coefficient(w, [j - 7 for j in positions]) * z[0]
                    quad += 1
                if all(len(a) == 1 for a in w):
                    r = [F(z[0])]
                    for j in positions:
                        r = [u + mean[j] * v for u, v in zip([*r, 0], [0, *r])]
                    assert r == z
                    sep += 1
                if len(w) == 1 and len(w[0]) >= 2 and all_bits < 3 and m == 2**23 - 1:
                    assert read_both(w) == z
                    all_bits += 1
        assert not f.read() and all_bits == 3
    print(
        "all linear",
        total,
        "quadratic sample",
        quad,
        "all separated",
        sep,
        "direct one-lane grids",
        all_bits,
    )


if __name__ == "__main__":
    trace(geometry())
    polynomials()
