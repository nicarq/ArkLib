from collections import Counter
from itertools import product

from paired import FIELD, Q, SIZE, STRIDE, WRAPS, base_hits, ceil_root, cube_hits, wrap_options


def profile(values, order):
    hits = Counter()
    size = len(values)
    for steps in product(range(size), repeat=order-1):
        table = values
        for s in steps:
            table = [tuple(a-b for a, b in zip(x, y))
                     for x, y in zip(table, table[s:]+table[:s])]
        counts = Counter(table)
        hits.update({x: counts[key] for x, key in enumerate(table)})
    return tuple(hits[x] for x in range(size))


def direct(radix, depth, order, u, v, w):
    size = radix**depth
    def digit(n, j):
        return n//radix**j % radix
    return profile([tuple(digit(x, j)-digit(x+u, j)-digit(x+v, j)+digit(x+w, j)
                          for j in range(depth)) for x in range(size)], order)


def recursive():
    for order in (2, 3):
        checked = strict = 0
        for radix, depth in ((2, 2), (2, 3), (3, 2)):
            size = radix**depth
            for triple in product(range(size), repeat=3):
                exact = sum(direct(radix, depth, order, *triple))
                bound = cube_hits(radix, order, depth, *triple)
                assert exact <= bound <= size**(order+1)
                strict += exact < bound
                checked += 1
        assert strict
        print("order", order, "direct low cubes", checked, "strict bounds", strict)
        for i in range(128):
            triple = (i % 16, i//8, (3*i+1) % 16)
            assert direct(16, 1, order, *triple) == base_hits(16, order, *triple)
        print("conditional one-digit histograms checked", 128)


def wraps():
    tests = 0
    for high in (8, 16, 256, 4096):
        pairs = list(product(range(high), repeat=2)) if high < 256 else [
            (0, 0), (high-1, 0), (2, high-3), (high//2, high//2), (4, 5), (17, 69)]
        for a, b in pairs:
            for carry in (5, 6):
                fast = [Counter(cases) for n, cases in wrap_options(a, b, high, carry)
                        for _ in range(n)]
                assert len(fast) == high
                for r in range(high):
                    possible = [{(r+s+j)//high for j in range(carry+1)}
                                for s in (0, a, b, a+b)]
                    counts = Counter((y-x, z-x, t-x) for x, y, z, t in product(*possible))
                    expected = Counter({key: count for key, count in counts.items()
                                        if key in WRAPS})
                    assert expected == fast[r]
                    tests += 1
    print("high residue wrap lists with multiplicities", tests)


def small_field():
    total = 0
    for size, gap, low in ((64, 3, 8), (81, 2, 9)):
        modulus = size-gap
        high = size//low
        for h, k in product(range(modulus), repeat=2):
            for s in range(4*modulus):
                entries = [s, s+h, s+k, s+h+k]
                w, x, y, z = [v//modulus for v in entries]
                assert (x-w, y-w, z-w) in WRAPS
                for n in entries:
                    assert (n % modulus+gap) % low == (n+gap*(1+n//modulus)) % low
                total += 1
    print("small-field wrap and digit identities", total)


def vertex_lists():
    for order in (2, 3):
        n = 2**order
        left = (0, 1) if order == 2 else (0, 1, 2, 4)
        for size in (2, 4, 8, 9):
            for part in (left, sorted(set(range(n))-set(left))):
                values = set()
                for x, *steps in product(range(size), repeat=order+1):
                    values.add(tuple((x+sum(t for i, t in enumerate(steps) if v >> i & 1)) % size
                                     for v in part))
                assert len(values) == size**len(part)
    print("both independent vertex lists for each order and four composite or prime sizes")


def ceilings():
    for d in (2, 3):
        for t in range(0, 2**20+1, 251):
            for adj in (-1, 0, 1):
                x = max(0, t**(2**d)+adj)
                r = ceil_root(x, d)
                assert x <= r**(2**d) and (not r or (r-1)**(2**d) < x)
    assert STRIDE**2 == Q == FIELD+99
    for u, v in product(range(1, SIZE), repeat=2):
        assert u + v*STRIDE < FIELD
        assert (Q//STRIDE)*u + (u+v*STRIDE) == u*(STRIDE+1)+v*STRIDE
    print("integer root ceilings, split stride and error numerators checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    recursive()
    wraps()
    small_field()
    vertex_lists()
    ceilings()
