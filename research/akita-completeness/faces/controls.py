from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod

from bounds import costs, root


def vertices(steps):
    table = [(0, 0)]
    for value in steps:
        table.extend([(x + value, j + 1) for x, j in table])
    return table


def literal(a, steps):
    moves = vertices(steps)
    counter = Counter()
    valid = 0
    for i in range(a):
        options = [list(range((x + i) % a, -j - 1, -a)) for x, j in moves]
        if sum(len(vals) - 1 for vals in options) > 7:
            continue
        valid += 1
        for lift in product(*options):
            total = sum((-1) ** j * z for z, (_, j) in zip(lift, moves))
            assert total % a == 0
            counter[total // a] += 1
    return sum(v * v for v in counter.values()), a * a - valid**2


def by_count(a, steps):
    moves = vertices(steps)
    counter = Counter()
    valid = 0
    for i in range(a):
        sum0 = 0
        n = 0
        neg = 0
        for dx, j in moves:
            t = (i + dx) % a
            sum0 += (-1) ** j * t
            if t >= a - j:
                n += 1
                neg += j % 2
        if n > 7:
            continue
        valid += 1
        for k in range(n + 1):
            counter[sum0 // a + neg - k] += comb(n, k)
    return sum(v * v for v in counter.values()), a * a - valid**2


def lifts():
    for a, d in [(4, 3), (4, 4), (8, 5), (8, 6), (8, 7), (16, 5)]:
        count = 0
        rejected = 0
        for h in combinations_with_replacement(range(a // 2), d - 1):
            w = factorial(d - 1) // prod(factorial(x) for x in Counter(h).values())
            hits, missing = literal(a, h)
            assert (hits, missing) == by_count(a, h)
            count += w
            rejected += missing * w
        assert count == (a // 2) ** (d - 1)
        print("base", a, "order", d, "tuples", count, "rejected", rejected)


def oriented_count(domain, base, q, order):
    total = 0
    for steps in product(domain, repeat=order - 1):
        moves = vertices(steps)
        sums = Counter()
        for i in range(q):
            digits = [divmod((i + v) % q, base) for v, j in moves]
            scores = tuple(
                sum((-1) ** j * k for k, (_, j) in zip(place, moves))
                for place in zip(*digits)
            )
            sums[scores] += 1
        total += prod(1 if s == 0 or 2 * s == q else 2 for s in steps) * sum(
            v * v for v in sums.values()
        )
    return total


def orientation():
    for base, order in ((2, 3), (3, 3), (2, 4)):
        q = base**2 + 1 + (base % 2)

        positive = oriented_count(range(q // 2 + 1), base, q, order)
        ordinary = 0
        for args in product(range(q), repeat=order + 1):
            point = args[0]
            all_vertices = vertices(args[1:])
            terms = [divmod((point + x) % q, base) for x, _ in all_vertices]
            ordinary += all(
                sum(k * (-1) ** j for k, (_, j) in zip(col, all_vertices)) == 0
                for col in zip(*terms)
            )
        assert ordinary == positive
        print("direct cubes", q ** (order + 1), "oriented successes", ordinary)


def checked_records():
    v = costs()
    assert max(v.values()) < 1
    lines = [
        list(map(int, line.split()))
        for line in (root / "faces.log").read_text().splitlines()
    ]
    assert lines[0][-3:] == [1478066176, 640457347, 0]
    assert [line[-3] for line in lines[1:3]] == [311458022976, 58890371051264]
    print("orders 3 to 5 match direct control counts")


if __name__ == "__main__":
    lifts()
    orientation()
    checked_records()
