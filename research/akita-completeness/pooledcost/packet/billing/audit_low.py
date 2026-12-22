from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, product
from math import prod
from random import Random

from certify_low import D, K, levels, policies
from phasegrid import C, R

assert __debug__


def rotation(p):
    a, b, c, d = p
    return (b, c, d, (-a) % 16)


def turns(p):
    for _ in range(4):
        yield p
        p = rotation(p)


def key(p):
    orbit = list(turns(p)) + list(turns(tuple((-x) % 16 for x in p)))
    return min(orbit + [x[::-1] for x in orbit])


@cache
def expanded(k):
    return Counter(
        tuple(a * b for a, b in zip(p, s, strict=True))
        for p in permutations(k)
        for s in product((-1, 1), repeat=4)
    )


factors = [
    min(D, -(-(1533 * R + 467 * (C[16 * x] + 1)) * D // (2000 * R))) for x in range(16)
]


def point(p, u):
    vals = [sum(a * b for a, b in zip(v, u, strict=True)) % 16 for v in turns(p)]
    return Q(max(prod(factors[(v + s) % 16] for v in vals) for s in (0, 8)), D**4)


@cache
def angular(p, k, h):
    return (
        Q(606001, 10**9)
        + Q(999394, 10**6)
        * sum(m * point(p, t) ** h for t, m in expanded(k).items())
        / 384
    )


def check():
    rng = Random(33)
    cases = Counter(key(p) for p in product(range(16), repeat=4))
    assert sum(cases.values()) == 65536
    menu = policies()
    samples = 0
    with open("tagged.out") as f:
        for (a, b), policies_at_b in menu.items():
            n = sum(any((x % 2) + b * (x % 4 == 2) for x in q) for q in cases)
            print("source representatives", b, n)
            for j, (t, m, z, base) in enumerate(policies_at_b):
                x, y, *vals = map(int, next(f).split())
                assert (x, y) == (a, b)
                if j % 13:
                    continue
                for _ in range(2):
                    while True:
                        p = tuple(rng.randrange(16) for i in range(4))
                        d = sum((x % 2) + b * (x % 4 == 2) for x in p)
                        if d > 0:
                            break
                    grid = levels(a, b)
                    idx = rng.randrange(1, len(grid))
                    h, s = divmod(grid[idx], d)
                    v = Q(0)
                    for k, c in zip(K, z, strict=True):
                        if c:
                            r = (
                                (d - s) * angular(p, k, h) + s * angular(p, k, h + 1)
                            ) / d
                            assert angular(key(p), k, h) == angular(p, k, h)
                            v += D * abs(c) * r
                    section = 5 * sum(x % 2 for x in p) + sum(x % 4 == 2 for x in p)
                    assert v <= vals[section * len(grid) + idx]
                    samples += 1
        assert not f.read()
    print("expanded source inequalities", samples)


if __name__ == "__main__":
    check()
