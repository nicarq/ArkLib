from fractions import Fraction
from itertools import product

assert __debug__
D = 2048
c = 256
q = 2**32 - 99
eta = Fraction(2**32, q)


def packet(t, j):
    z = 256 * t + j - 16768
    return z // 11 if z >= 0 else None


def layout():
    pairs = 0
    for a in range(65, 109):
        for b in range(a + 1, 109):
            d = 256 * (b - a) % 11
            if not d:
                continue
            pairs += 1
            x, y = (a, b) if d <= 5 else (b, a)
            d = min(d, 11 - d)
            L = 11 - d

            def touched(j, rows=(a, b)):
                return {packet(t, j) for t in rows} - {None}

            for t in (a, b):
                phases = [(256 * t + i - 16768) % 11 for i in range(256)]
                complete = [
                    j for j in range(246) if packet(t, j) is not None and phases[j] == 0
                ]
                assert len(complete) >= 1
                assert (
                    len({packet(t, j) for j in range(256)} - {None})
                    <= len(complete) + 2
                )
                for j in complete:
                    start = j if t == x else j + d
                    assert start + L <= 256
                    assert (256 * x + start - 16768) % 11 == 0
                    assert (256 * y + start - 16768) % 11 == d
            for start in range(257 - L):
                if (256 * x + start - 16768) % 11:
                    continue
                assert all(
                    touched(j) == touched(start) for j in range(start, start + L)
                )
                assert packet(x, start) != packet(y, start)
            assert all(
                len(touched(j + 1) - touched(j)) <= 1
                and len(touched(j) - touched(j + 1)) <= 1
                for j in range(255)
            )
    assert pairs <= 946
    assert all(8 * (11 - d) >= 4 * 11 for d in range(1, 6))
    return pairs


def letters(d, i, t):
    return range(8 * (t + i * d), 8 * (t + i * d + 1))


def groups(d, i, t):
    return {(i, k // 11) for k in letters(d, i, t)}


def tests(d, j, i):
    for k, t in product(range(11 - d), repeat=2):
        if len({j, k, t}) < 3:
            continue
        pivots = set().union(*(groups(d, a, b) for a in range(2) for b in (j, k)))
        given = groups(d, 1 - i, t)
        for z in sorted(groups(d, i, t) - pivots):
            p = sum(3 - int(a % 11 == 10) for a in letters(d, i, t) if a // 11 == z[1])
            for omitted in [None, *sorted(given - pivots)]:
                F = (pivots | given) - {omitted}
                cost = 3 * sum(
                    (1 - i, a // 11) == omitted for a in letters(d, 1 - i, t)
                )
                if cost < p:
                    assert z not in F
                    yield F, z[1], p, cost, (j, k, t, omitted)


def certificate(d, j):
    best = Fraction(-1)
    witness = None
    for first, second in product(tests(d, j, 0), tests(d, j, 1)):
        F, r, p, a, _ = first
        G, s, h, b, _ = second
        tau = {(1 - i, (r + s - k) % 8) for i, k in G}
        if tau & (F | {(0, r)}):
            continue
        value = Fraction(p * h - a * h - b * p, p + h)
        if value > best:
            best, witness = value, (first, second)
    assert best >= 2, (d, j, best)
    return best, witness


def check():
    n = layout()
    print("eligible pairs", n)
    for d in range(1, 6):
        values = [certificate(d, j)[0] for j in range(11 - d)]
        print("offset", d, "minimum price", min(values))
    assert Fraction(5 * 2**32, 4 * q) ** D * Fraction(1, 8 ** (7 * c)) < Fraction(
        1, 2**4700
    )
    assert eta**c < 2
    assert 8 ** (2 * D) * 2**20479 < q ** (4 * c)
    assert 8 ** (3 * D) * 2**14335 < q**1024
    failure = 256 * Fraction(1, 2**187) + Fraction(1, 2**20479)
    failure += 2 * Fraction(1, 2**4700) + Fraction(1, 2**511)
    assert 946 * (2 * failure + 4 * Fraction(1, 2**28670)) < Fraction(1, 2**168)
    print("common exception < 2^-168")


if __name__ == "__main__":
    check()
