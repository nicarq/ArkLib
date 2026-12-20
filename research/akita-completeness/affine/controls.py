from collections import Counter
from fractions import Fraction
from itertools import product

from bounds import Q, collisions


def digit_tables():
    count = [1]
    for k in range(1, 17):
        step = [0]*(len(count)+15)
        for i, x in enumerate(count):
            for digit in range(16):
                step[i+digit] += x
        count = step
        assert sum(count) == 16**k
        assert sum(x*x for x in count) == collisions(k)
    print("direct digit convolution agrees for 1 through 16")


def pack(x):
    p = [0]*128
    for k in range(16):
        p[k], p[k+64] = x[4*k], x[4*k+64]
        for j in range(1, 4):
            a, b = x[4*k+j], x[4*k+68-j]
            p[k+16*j] = a+b
            p[k+64+16*(4-j)] = b-a
    return p


def rank(rows):
    pivots = {}
    for row in rows:
        for i, v in enumerate(row):
            if not v:
                continue
            if i not in pivots:
                pivots[i] = [x*pow(v, -1, Q) % Q for x in row]
                break
            row[:] = [(x-v*y) % Q for x, y in zip(row, pivots[i])]
    return len(pivots)


def placement():
    columns = [pack([int(i == j) for j in range(128)]) for i in range(128)]
    assert rank([c[:] for c in columns]) == 128
    for root in (983270775, -983270775):
        assert root**2 % Q == Q-1
        for start in (0, 64):
            assert rank([[(c[j]+root*c[j+64]) % Q for j in range(64)]
                         for c in columns[start:start+64]]) == 64
    print("packing ranks 128 and 64 for either half at both roots")
    for name, start, groups, size in (("T1", 0, [(64, 256)], 16384),
                                      ("15", 28*16, [(36, 256)], 9216),
                                      ("29", 224, [(1, 2048), (5, 256)], 3328)):
        used = set()
        position = start*128
        sides = Counter()
        for chunks, width in groups:
            for _ in range(chunks):
                for j in range(width):
                    at = {position+j+d*width for d in range(8)}
                    assert not used.intersection(at)
                    used.update(at)
                    side, = {i//64 % 2 for i in at}
                    sides[side] += 1
                position += 8*width
        assert sides == {0: size//2, 1: size//2}
        assert used == set(range(start*128, position))
        assert position == (432 if name == "29" else 1024)*128
        print(name, "logical words per side", sides[0], "small entries", start, position//128)


def degree(row):
    return max((i for i, x in enumerate(row) if x), default=-1)


def quotient_values(x, n, elems, c):
    powers = [x]
    for _ in range(n-1):
        last = powers[-1]
        powers.append((c*last[-1] % 5,) + last[:-1])
    values = {}
    for a in elems[1:]:
        y = tuple(sum(i*j for i, j in zip(a, col)) % 5 for col in zip(*powers))
        assert any(y) and y not in values
        values[y] = a
    return values


def intersections(n):
    elems = list(product(range(5), repeat=n))
    pairs = Counter()
    best = {}
    for x in elems[1:]:
        if x[degree(x)] != 1:
            continue
        left = quotient_values(x, n, elems, 2)
        right = quotient_values(x, n, elems, -2)
        for y in left:
            key = left[y], right[y]
            pairs[key] += 4
            best[key] = min(best.get(key, n), max(degree(x), degree(y)))
    counts = Counter()
    counts[n] = (5**n-1)**2 - len(pairs)
    for key, fiber in pairs.items():
        r, = [i for i in range(n) if 5**(n-i) == fiber+1]
        counts[r] += 1
        assert best[key] <= r
    assert counts[0] == 4 and counts[n] > 0
    print("nonzero slope pairs over F5, n", n, "by dimension gain", sorted(counts.items()))
    indeterminate = (0, 1)+(0,)*(n-2)
    assert all(quotient_values(x, n, elems, 2).get(y) != indeterminate
               for x in elems[1:] if degree(x) == 0 for y in elems[1:] if degree(y) == 0)
    print("same modulus twice, equal slope X gives gain 0 but no constant pair")


def norm_squared(exponents):
    counts = Counter(i % 3 for i in exponents)
    a, b, c = (counts[i] for i in range(3))
    return a*a+b*b+c*c-a*b-b*c-c*a


def graph():
    field = range(3)
    phases = [(0, i, j) for i, j in product(field, repeat=2)]
    peaks = {h: max(norm_squared(h[z]+a*z for z in field) for a in field)
             for h in phases}
    checked = 0
    equality = 0
    for f, g, h in product(phases, repeat=3):
        for slope, offset in product(field, repeat=2):
            actual = norm_squared(f[x]+g[(x+slope*z+offset) % 3]+h[z]
                                  for x, z in product(field, repeat=2))
            assert actual <= 9*peaks[h]
            equality += actual == 9*peaks[h]
            checked += 1
    square = (0, 1, 1)
    assert peaks[square] == 3 < norm_squared(square[x]-square[x] for x in field)
    print("F3 graph inequalities", checked, "tight", equality, "cancelling pivot cannot be charged")


def binary_rank(rows, mask):
    nonzero = {v for i, v in enumerate(rows) if mask >> i & 1 and v}
    return min(2, len(nonzero))


def basis_slots(rows):
    by_slot = tuple(rows[i] for i in (0, 1, 1, 2, 2, 3))
    dim = binary_rank(rows, 15)
    bases = [i for i in range(64) if bin(i).count('1') == dim and binary_rank(by_slot, i) == dim]
    return {a | b for a in bases for b in bases if not (a & b)}


def basis_check():
    layouts = list(product(range(4), repeat=4))
    pairs = {rows: basis_slots(rows) for rows in layouts}
    masks = range(16)
    ranks = {rows: [binary_rank(rows, m) for m in masks] for rows in layouts}
    space = [sum(v for i, v in enumerate((1, 2, 2, 1)) if not (m >> i & 1)) for m in masks]
    count = 0
    for a, b in product(layouts, repeat=2):
        left, right = ranks[a], ranks[b]
        t = left[-1]+right[-1]
        all_cuts = all(2*(t-left[m]-right[m]) <= space[m] for m in masks)
        packed = any(not (x & y) for x in pairs[a] for y in pairs[b])
        assert all_cuts == packed
        count += packed
    print("two binary 4-by-2 matrices, basis packing agrees on", len(layouts)**2, "pairs, feasible", count)


def nine_rows():
    checked = 0
    for mask in range(512):
        fixed = bin(mask).count("1")
        end = (mask & 1)+(mask >> 8)
        inside = fixed-end
        available = 16-2*inside-end
        conditional = 4-min(fixed, 4)
        assert 4*conditional <= available
        if conditional:
            assert 7-inside >= conditional
            charts = 2*(9-fixed-conditional)*(conditional+1)
            assert 48*2*conditional-32*charts < 16
            assert 60*2*conditional-32*charts < 72
        checked += 1
    print("rank (4,4) evaluation spaces, cuts and older chart tests miss on", checked, "row subsets")
    assert 2*(8-1) > 16-2*2
    print("two repeated interior rows of joint rank one force a qualifying cut at rank eight")


def marks():
    count = 0
    for n, i, j in product(range(1, 9), range(11), range(11)):
        t, q = Fraction(i, 10), Fraction(j, 10)
        for k in range(11-j):
            x = Fraction(k, 10)
            z = Fraction()
            for _ in range(n):
                z = q*z+x
            z += q**n
            assert 0 <= z <= 1 and (t-q)*max(0, z-t**n) <= x
            count += 1
    print("marked retry comparisons including q = 1", count)


if __name__ == "__main__":
    digit_tables()
    placement()
    intersections(2)
    intersections(4)
    graph()
    basis_check()
    nine_rows()
    marks()
