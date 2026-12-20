from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import gcd

PRIME = 4294967197


def independent(rows):
    pivots = {}
    for c in rows:
        work = {i: v % PRIME for i, v in c.items() if v % PRIME}
        while work:
            key = min(work)
            leading = work.pop(key)
            if key not in pivots:
                inv = pow(leading, PRIME - 2, PRIME)
                pivots[key] = {i: (v * inv) % PRIME for i, v in work.items()}
                break
            for i, v in pivots[key].items():
                value = (work.get(i, 0) - leading * v) % PRIME
                if value:
                    work[i] = value
                else:
                    work.pop(i, None)
    return len(pivots)


def certify(p, fixed, check, split=False):
    size = 6 * p
    width = gcd(256, size)
    cycles = [
        [(j + 256 * i) % size for i in range(size // width)] for j in range(width)
    ]
    assert sorted(x for row in cycles for x in row) == list(range(size))
    slots = list(range(size))
    labels = list(range(size, size + 22))
    for j in sorted(fixed, reverse=True):
        old = slots[j % size]
        new = labels[j % 11 + 11 * (split and j > 127)]
        if old != new:
            slots = [new if i == old else i for i in slots]
            labels = [new if i == old else i for i in labels]

    def determinant(row, u, v, value=1):
        if u < v:
            row[u * 512 + v] += value
        elif v < u:
            row[v * 512 + u] -= value

    equations = []
    for left in reversed(cycles):
        for right in cycles:
            if left[0] <= right[0]:
                continue
            parts = [defaultdict(int) for _ in left]
            for a, x in enumerate(left):
                for b, y in enumerate(right):
                    determinant(parts[(a + b) % len(left)], slots[x], slots[y])
            equations.extend(reversed(parts))

    projected = (
        list(zip(labels[:11], labels[11:]))
        if split
        else [(slots[c % size], labels[c % 11]) for c in check]
    )
    tests = []
    for i, (x, y) in enumerate(projected):
        for u, v in projected[:i]:
            relation = defaultdict(int)
            determinant(relation, x, u)
            determinant(relation, y, v)
            determinant(relation, x, v, -1)
            determinant(relation, y, u, -1)
            tests.append(relation)
    if len(set(projected)) == 1 or all(x == y for x, y in projected):
        return 0
    return independent(tests + equations) - independent(equations)


def sections(p, a, lower=16):
    return [
        j
        for j in range(lower, 256)
        if j // 8 != 27 and not (j // 64 == a and j % 64 <= 52)
    ]


def run():
    cuts = {(28, 2): 45, (36, 0): 48, (36, 1): 14, (36, 2): 45, (36, 3): 3, (40, 0): 27}
    cases = layers = 0
    for p, a in product((40, 36, 32, 28, 24), range(4)):
        c = sections(p, a)
        if (p, a) in cuts:
            assert certify(p, c, (), True) == cuts[p, a]
        if a == 0 and p in (36, 40):
            step = 8 if p == 36 else 16
            for r in (53, 53 - step):
                test = list(range(r - step, r))
                assert not certify(p, c, test)
                c.extend(test)
                layers += 1
        if a and (p, a) in cuts:
            test = list(range(a * 64, a * 64 + 8))
            assert not certify(p, c, test)
            c.extend(test)
            layers += 1
        h = [64 * a + i for i in range(4, 12) if 64 * a + i not in c]
        assert not certify(p, c, h)
        layers += 1
        cases += 1
    print(
        cases,
        "strips,",
        layers,
        "increments and",
        len(cuts),
        "jump ranks by 256-step shifts",
    )
    assert certify(36, sections(36, 2, 32), (), True) == 55
    assert certify(40, sections(40, 0), range(4, 12)) > 0
    assert certify(28, sections(28, 2), range(132, 140)) > 0
    print("rejected truncated compensators, direct strip and omitted first layer")


def bounds():
    for p in [24, 28, 32, 36, 40]:
        for col in range(256):
            corrections = defaultdict(int)
            for j, w in ((col, 1), (col + 704, -1)):
                corrections[j] += w
                corrections[1408 + (j - 1408) % p] -= w
            assert all(i == col or i >= 640 for i in corrections)
            for i in range(p):
                assert not sum(v for k, v in corrections.items() if k % p == i)
            for i in range(11):
                assert not sum(
                    v for k, v in corrections.items() if k < 1408 and k % 11 == i
                )
    q = PRIME
    mass = Fraction(1, 2**90) + Fraction(1, 2**200) + 8 * Fraction(1, 2**735)
    for mode in range(3):
        dual = sum(q**i for i in range(64 if mode == 1 else 128))
        single = 2 * sum(q**i for i in range(64))
        n = (9208, 11256, 11001)[mode]
        k = (4604, 0, 7929)[mode]
        size = dual * (1 << (4 * n))
        if mode == 1:
            size *= 2
        else:
            size += single * (1 << (8 * k))
        probability = Fraction(size << (0 if mode == 2 else 16384), q**2048)
        assert probability < 1 / Fraction(2**86)
        mass += probability * (3 if mode == 2 else 1)
    assert mass * Fraction(251, 250) * 2**83 < 1
    print("1280 scalar corrections, both strip counts and final transfer passed")


if __name__ == "__main__":
    run()
    bounds()
