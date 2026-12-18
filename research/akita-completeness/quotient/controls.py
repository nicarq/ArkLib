from collections import Counter
from fractions import Fraction
from itertools import product

from words import Q, SIGNED, cap, cells, extend, minimum_miss


def dot(x, y, q):
    return sum(a*b for a, b in zip(x, y, strict=True)) % q


def digit_table(x, weights, q, count):
    table = []
    values = [(a*x+q//2) % q-q//2 for a in weights]
    for _ in range(count):
        plane = [(v+4) % 8-4 for v in values]
        values = [(v-d)//8 for v, d in zip(values, plane, strict=True)]
        table.append(plane)
    assert not any(values)
    return table


def brute_miss(weights, rows, q):
    result = sum(mass for mass, _ in rows)
    for test in product(range(q), repeat=len(weights)):
        if not any(test) or dot(test, weights, q):
            continue
        counts = Counter()
        for mass, row in rows:
            counts[dot(test, row, q)] += mass
        result = min(result, sum(counts.values())-max(counts.values()))
    return result


def small_fields():
    checks = 0
    for q in (5, 7, 11, 13):
        for w in ((1, -1), (1, 2, -1), (-2, -1, 1), (1, 2, 3), (1, 1, 2)):
            profiles = [digit_table(x, w, q, 2) for x in range(q)]
            upper = cap(w, q, (1,))
            for t in product(range(q), repeat=len(w)):
                if not any(t):
                    continue
                table = Counter(tuple(dot(t, plane, q) for plane in profile) for profile in profiles)
                assert Fraction(max(table.values()), q) <= upper
                checks += 1
            for modulus in (8, 64):
                shifts = tuple(4*((modulus-1)//7)-q*i for i in range(len(w)))
                parts = list(cells(w, 0, modulus, modulus, shifts))
                flat = [v for a, b, v in parts for _ in range(a,b)]
                assert flat == [tuple((u*j+h)//modulus for u, h in zip(w, shifts, strict=True))
                                for j in range(modulus)]
                rows = [(b-a, v) for a, b, v in parts]
                assert minimum_miss(w, rows, q) == brute_miss(w, rows, q)
    print("direct enumeration of", checks, "nonzero tests and 40 weighted carry tables")


def boundaries():
    checked = 0
    for a, b, wrap in cells(SIGNED, -(Q//2), Q//2+1, Q, (Q//2,)*8):
        for x in (a, a+1, (a+b)//2, b-2, b-1):
            table = digit_table(x, SIGNED, Q, 11)
            for n in (2, 4, 6, 8, 10):
                m = 8**n
                h = 4*((m-1)//7)
                for i, v in enumerate(SIGNED):
                    low = sum(8**j*table[j][i] for j in range(n))
                    z = v*(x % m)-wrap[i]*Q
                    assert low == z-m*((z+h)//m)
                    checked += 1
    print("centered wrap boundaries and interior", checked, "prefix identities")


def rank(rows, q):
    space = []
    for row in rows:
        space = extend(space, row, q)
    return len(space)


def short_space():
    q, c = 5, 2
    assert (c*c+1) % q == 0
    a = [(1, 0, 0), (0, 1, 0)]

    def shift_minus(v):
        return tuple((s-c*x) % q for s, x in zip((0, *v[:-1]), v, strict=True))

    helper = [shift_minus(v) for v in a]
    short = helper[:1]
    assert rank([*helper, shift_minus(short[0])], q) == 2
    assert rank([*helper, shift_minus(helper[1])], q) == 3
    dim = rank(a+helper, q)
    residual = dim-rank(helper, q)
    paired = dim-rank([*helper, *(shift_minus(v) for v in a)], q)
    assert paired == (dim-rank(short, q))//2 == 1
    assert paired > residual//2
    print("unconditional halving fails, short subspace gives the sharp bound", paired)


def opening_ranks():
    q = 17
    for a, b in ((1, 0), (1, 1), (1, 2), (1, 3)):
        for n in (2, 3, 4, 5):
            columns = []
            for x in (a, b):
                for j in range(n):
                    column = [0]*(n+3)
                    column[j+x] = 1
                    columns.append(column)
            assert rank(columns, q) == n+min(n,abs(a-b))
    print("16 opening products, including coincident and independent rows")


if __name__ == "__main__":
    small_fields()
    boundaries()
    short_space()
    opening_ranks()
