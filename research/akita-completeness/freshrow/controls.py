"""Finite checks for offset cancellation, conditional frequencies and the output test."""
from collections import Counter
from itertools import product

from bounds import ROWS, SIZES, VAR, dense, interior, majorant, many, rows_needed, single


def offset():
    p = 7
    vectors = list(product(range(p), repeat=2))
    count = 0

    def image(u, x):
        a, b = u
        return ((a*x+a*a+b) % p, (b*x+a*b) % p)

    for lam in vectors[1:]:
        for v, w in product(range(p), repeat=2):
            differences = Counter(sum(l*(i-j) for l, i, j
                                      in zip(lam, image(u, v), image(u, w), strict=True)) % p
                                  for u in vectors)
            assert differences == ({0: p*p} if v == w else {k: p for k in range(p)})
            count += 1
    assert len({image((0, 0), v) for v in range(p)}) == 1
    assert [((u*u-u*u) % p) for u in range(p)] == [0]*p
    assert len({(u*v-u*u) % p for u, v in vectors}) == p
    print("orthogonality checks", count, "fixed zero tape gives one image")


def slice_law():
    p = 3
    generators = ((1, 0), (1, 0), (0, 1), (0, 1), (1, 2))
    vectors = list(product(range(p), repeat=len(generators)))

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y, strict=True)) % p

    def syndrome(x):
        return tuple(dot(x, c) for c in zip(*generators, strict=True))

    dual = [tuple(dot(x, g) for g in generators) for x in product(range(p), repeat=2)]
    assert len(set(dual)) == p**2
    assert min(sum(t != 0 for t in x) for x in dual if any(x)) == 3
    for indices in ((0, 2), (1, 3), (0, 1)):
        distinct = len({tuple(x[j] for j in indices) for x in dual})
        assert (distinct == len(dual)) == (indices != (0, 1))
    for size in (1, 2):
        for subset in product((0, 1), repeat=5):
            if sum(subset) == size:
                chosen = tuple(i for i, flag in enumerate(subset) if flag)
                counts = Counter((syndrome(x), tuple(x[j] for j in chosen)) for x in vectors)
                assert len(counts) == p**(2+size) and set(counts.values()) == {p**(3-size)}
    assert len({(syndrome(x), x[0], x[1], x[4]) for x in vectors}) < p**5
    print("two independent projections, one rejected pair, exact support threshold 3")


def duplications():
    labels = list(range(710))
    for r in ROWS:
        a, b, c, d, *_ = sorted(interior(r))
        labels[b], labels[d] = a, c
    assert len(set(labels)) == 650
    for r in ROWS:
        inside = [labels[j] for j in interior(r)]
        assert len(set(inside)) == len(inside)-2
        assert len(inside)-4 >= 18
        assert sum(v == 1 for v in Counter(inside).values()) == len(inside)-4
        assert single(len(inside)-4) == 17
    print("two duplicated pairs per row, 650 distinct, retained", min(SIZES)-4)
    for r in ROWS:
        assert all(any(k % 300 == j % 300 for k in range(710) if k not in interior(r))
                   for j in interior(r))
    copies = Counter(j % 300 for j in range(710))
    exposed = set(range(710))-set().union(*(interior(r) for r in ROWS))
    free = set(copies)-{j % 300 for j in exposed}
    assert len(free) <= 300 and 2*(sum(SIZES)-len(free)) > sum(SIZES)
    print("period 300: no isolated row, too few disjoint coordinates for the full window")


def sparse():
    for n in (8, 9):
        grid = list(product((0, 1), repeat=n))
        even = [x for x in grid if sum(x) % 2 == 0]
        for k in range(9):
            a = sum(sum(x)**k for x in grid)
            b = sum(sum(x)**k for x in even)
            assert (a == 2*b) == (k < n)
    assert majorant(0) == 9*VAR**4
    assert majorant(-3*80*4816) > majorant(150000)
    assert -3*80*4816 < -150000
    for z in range(-600000, 600001, 731):
        expanded = z**8-12*VAR*z**6+42*VAR**2*z**4-36*VAR**3*z**2+9*VAR**4
        assert expanded == majorant(z)
        if abs(z) >= 150000:
            assert majorant(z) >= majorant(150000)
    print("parity support 9 preserves degree 8, support 8 can change it")


def dense_controls():
    assert rows_needed(531) == 24 and rows_needed(530) == 24
    assert sum(sorted(SIZES, reverse=True)[:23]) == 517
    assert all(dense(d)[1] <= 20 for d in range(1, 141))
    assert many([13]*30, 24, 5) == 21 and many([13]*30, 2, 5) > 10**9
    assert many([17]*30, 2, 52) == 17
    print("all dense dimensions 1 through 140, low-support failure retained")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    offset()
    slice_law()
    duplications()
    sparse()
    dense_controls()
