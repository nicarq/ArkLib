from fractions import Fraction as F
from functools import cache
from itertools import product
from math import comb, prod

Q = 2**32 - 99
FIELD = Q**4
STEP = 8**8
BITS = (96, 96, 96, 96, 96, 96, 96, 93, 70, 70)


def boxes():
    lo, hi = -(Q - 1) // 2, (Q + 1) // 2

    def whole(n):
        d = 4 * (8**n - 1) // 7
        return max(0, (hi + d) // 8**n + (-(lo + d) // 8**n))

    counts = [whole(j) - 8 * whole(j + 1) for j in range(11)]
    assert counts == [5, 11, 5, 7, 7, 7, 7, 7, 7, 7, 3]
    p = [F(x * 8**i, Q) for i, x in enumerate(counts)]
    assert sum(p) == 1
    c = [F(499, 500) * sum(p[j + 2 :]) for j in range(8)] + [F(733, 1000)] * 2
    for x in product((0, 1), repeat=10):
        m = sum(
            t * F(47, 54) ** sum(x[: max(0, i - 1 if i < 10 else 10)])
            for i, t in enumerate(p)
        )
        assert m <= prod(1 - y * z * F(7, 54) for y, z in zip(c, x, strict=True))
    atoms = [1 - F(7, 108) * a for a in c]
    for j, a in enumerate(atoms):
        assert a**1000 * 2 ** BITS[j] <= 1
        cost = a * (atoms[j + 8] if j < 2 else 1)
        assert cost**1000 * 2**167 >= 1
    assert all(v * F(7, 54) >= F(19, 200) for v in c)
    print("vertices 1024, guaranteed millibits and erasure ceiling", *BITS, 167)


def table(row):
    first = (256 * row - 16768) * 8
    groups = range((first + 10) // 11, (first + 2048) // 11)
    assert len(groups) in (185, 186)
    assert min(groups) >= 0 and max(groups) < 8192
    band = {x // 1024 for x in groups}
    if row > 95:
        assert band == (
            {5, 6} if row == 98 else {5} if row < 98 else {6} if row < 104 else {7}
        )
    a = [{} for _ in range(8)]
    for group in groups:
        for j, c in enumerate(BITS):
            h, t = divmod(group * 11 - first + j, 8)
            assert h not in a[t] and h + int(t == 7) < 256
            a[t][h] = c
    return a


def split_equations(active, bit, ratio):
    for y in range(256):
        if y & bit:
            continue
        v = {}
        for h, t in [(y, 1)] if ratio is None else [(y + bit, 1), (y, -ratio)]:
            for u, c in [(h - 1, t), (h, -STEP * t)]:
                if u in active:
                    v[u] = (v.get(u, 0) + c) % Q
        yield v


def rank(matrix):
    basis = {}
    for row in matrix:
        while row:
            k = max(row)
            p = row.pop(k)
            if p == 0:
                continue
            if k not in basis:
                inv = pow(p, -1, Q)
                basis[k] = {j: x * inv % Q for j, x in row.items() if x}
                break
            for j, x in basis[k].items():
                row[j] = (row.get(j, 0) - p * x) % Q
    return len(basis)


@cache
def wraps(active):
    values = {(a - STEP * b) % Q for a, b in product((-1, 0, 1), repeat=2)}
    ratios = {a * pow(b, -1, Q) % Q for a in values for b in values if b}
    assert len(values) == 9 and len(ratios) == 27
    allowed = set(active)
    return [
        16 * rank(split_equations(allowed, 1 << i, s))
        for i in range(8)
        for s in [None, *sorted(ratios)]
    ]


def units(bits):
    return F(1, 2 ** (bits // 1000))


def compare(t, boundary):
    costs = sorted(list(t.values()) * 16)
    total = sum(costs)
    top = costs[-1]
    red = 16 * units(total // 2)
    if boundary:
        red += sum(units(sum(costs[:k])) for k in wraps(tuple(sorted(t))))
    else:
        for i in range(8):
            high = 16 * sum(v for j, v in t.items() if (j >> i) & 1)
            red += 4 * units(min(high, total - high))
    for n in range(2, 6):
        red += comb(12, n) * 9 ** (2**n) * units(total - top * 2 ** (12 - n))
    red += comb(12, 6) * units(total // 2 - 32 * top)
    return (FIELD - 1) * units(total) + 12 * red, total


def cover(rows, quota):
    base = F(0)
    plain = F(0)
    least = 10**9
    for r in rows:
        row = [compare(t, i == 7) for i, t in enumerate(table(r))]
        least = min(least, *(z for _, z in row))
        plain += 128 * F(110, FIELD)
        base += 16 * sum(v for v, _ in row)
    erasure = (quota * 167 + 999) // 1000
    bound = plain + base * 2**erasure
    bits = next(k for k in range(1, 200) if bound * 2**k >= 1) - 1
    print(len(rows), quota, least, erasure, bits)
    return bits


def main():
    boxes()
    print("rows, erased words, minimum millibits, erasure bits, saving")
    assert cover(range(66, 96), 235) >= 98
    assert cover([i for i in range(96, 109) if i != 98], 264) >= 94
    assert cover(range(66, 96), 0) >= 109
    assert cover([i for i in range(96, 109) if i != 98], 140) >= 110


if __name__ == "__main__":
    main()
