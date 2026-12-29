from fractions import Fraction
from functools import cache
from itertools import product

assert __debug__


def patterns(i=0, blocks=()):
    if i == 6:
        if len(blocks) >= 2:
            active = frozenset.union(*blocks)
            yield tuple(active - block for block in blocks)
        return
    yield from patterns(i + 1, blocks)
    for k, block in enumerate(blocks):
        merged = blocks[:k] + (block | {i},) + blocks[k + 1 :]
        yield from patterns(i + 1, merged)
    yield from patterns(i + 1, blocks + (frozenset([i]),))


@cache
def tests(d, support, side):
    out = []
    for t in support:
        start = 8 * (t + d * side)
        for r in {j // 11 for j in range(start, start + 8)}:
            cost = [0] * 16
            p = 0
            for i, column in product((0, 1), support):
                s = 8 * (column + d * i)
                for j in range(s, s + 8):
                    if (i, column) == (side, t):
                        if j // 11 == r:
                            p += 3 - int(j % 11 == 10)
                    else:
                        k = (1 - 2 * side) * (j // 11 - r) % 8
                        cost[k + 8 * int(i != side)] += 3
            if p > cost[0]:
                out.append((p, cost))
    return out


@cache
def price(d, left, right):
    best = Fraction(-100)
    for (p, v), (h, w) in product(tests(d, left, 0), tests(d, right, 1)):
        loss = h * v[0] + p * w[0]
        loss += sum(min(h * x, p * y) for x, y in zip(v[1:], w[1:]))
        best = max(best, Fraction(p * h - loss, p + h))
    return best


def check():
    cases = [x for x in patterns() if min(map(len, x)) > 1]
    assert len(cases) == 642
    expected = [
        Fraction(12, 5),
        Fraction(45, 13),
        Fraction(12, 5),
        Fraction(17, 14),
        Fraction(12, 5),
    ]
    for d, bound in enumerate(expected, 1):
        minimum = min(
            max(price(d, a, b) for a, b in product(x, repeat=2)) for x in cases
        )
        assert minimum == bound and minimum > 1
        print("offset", d, "patterns", len(cases), "minimum", minimum)
    q = 2**32 - 99
    D = 2048
    c = 256
    assert Fraction(2**32, q) ** D < 2
    assert 8 ** (4 * D * 2) * 2**16382 < q ** (1024 * 2)
    assert 7 * 3 * c > 5300
    errors = 256 * Fraction(1, 2**187)
    errors += 6 * Fraction(1, 2**5300) + 642 * Fraction(1, 2**255)
    assert 946 * (2 * errors + 4 * Fraction(1, 2**16382)) < Fraction(1, 2**168)
    print("common exception < 2^-168")


if __name__ == "__main__":
    check()
