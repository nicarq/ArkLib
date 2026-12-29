from bisect import bisect_right
from fractions import Fraction as Q
from functools import cache
from itertools import combinations

assert __debug__


def subs(I):
    return [tuple(j) for t in range(len(I) + 1) for j in combinations(I, t)]


def g(t, c):
    v = 256 * t + c - 16768
    return v // 11 if 0 <= v < 11264 else None


@cache
def stream(E, d):
    seen = set()
    gains = []
    for i, c in enumerate(range(256)[::d]):
        ids = [g(t, c) for t in E if g(t, c) is not None]
        row = set(ids)
        assert len(row) == len(ids)
        new = row - seen
        if i:
            assert len(new) <= 1
            if new:
                (packet,) = new
                gains.append([packet, 0])
            if gains and gains[-1][0] in row:
                gains[-1][1] += 1
        else:
            gains.extend([x, 0] for x in sorted(row))
        seen.update(new)
        if not i:
            gains.append([None, 0])
    return tuple((x, w) for x, w in gains if x is not None)


@cache
def scans(E, d):
    p = sorted(w for x, w in stream(E, d))
    return [sum(p[:i]) for i in range(len(p) + 1)]


@cache
def costs(E):
    return tuple(max(p, q) for p, q in zip(scans(E, 1), scans(E, -1)))


def upper(E, q, f):
    if not E:
        return 0
    return min(q, bisect_right(costs(E), q + f + len(E) - 1) - 1)


@cache
def obstruction(H, f):
    m = 0
    for E in subs(H):
        for D in subs(H):
            if set(E) | set(D) != set(H) or E > D:
                continue
            mixed = set(E) & set(D)
            for q in range(1, len(costs(H))):
                a = upper(E, q, f)
                b = upper(D, q, f)
                if (E == H and a < q) or (D == H and b < q) or a + b < q:
                    continue
                y = min(a if E else q, b if D else q, a + b - q if mixed else q)
                m = max(m, y)
    return m


def solve(I, f):
    return max(obstruction(H, f) for H in subs(I) if H)


def threshold(I, f):
    return max(
        (q, H)
        for H in subs(I)
        if H
        for q in range(len(costs(H)))
        if costs(H)[q] <= q + f + len(H) - 1
    )


choices = ((0, 2), (1, 3), (0, 2, 4), (0, 1, 2), (0, 1, 2, 4))


def check():
    rows = [tuple(range(t, t + 40, 8)) for t in range(65, 77)]
    assert all(len(I) == 5 for I in rows)
    for I in rows:
        sets = [{g(t, c) for c in range(256)} - {None} for t in I]
        assert len(set.union(*sets)) == sum(map(len, sets))
        assert all(len(P) <= 25 for P in sets)
    for f, test in [
        (0, [15, 4, 4, 7, 9, 14]),
        (1, [16, 5, 5, 7, 10, 16]),
        (2, [17, 5, 5, 8, 11, 18]),
        (4, [19, 6, 6, 9, 13, 19]),
        (6, [21, 6, 6, 10, 15, 21]),
        (8, [23, 7, 7, 11, 17, 22]),
    ]:
        a = [1 + max(threshold(I, f)[0] for I in rows)]
        for J in choices:
            a.append(1 + max(solve(tuple(I[j] for j in J), f) for I in rows))
        print(f, a, flush=True)
        assert a == test

    assert 3**6 * 63 * 8 * 256 * Q(1, 2**187) < Q(1, 2**160)
    assert 2 * sum(128**i for i in range(5)) < (2**32 - 99) // 2


def rank(L, period):
    A = {i for i in L if i < 256}
    B = {i % period for i in L if i >= 256}
    assert len(A | B) < 256
    return len(A | B) + bool(A & B)


@cache
def test(E, period):
    def charge(d):
        L = set()
        v = 0
        for x, w in stream(E, d):
            r = rank(L, period)
            L.add(x)
            v += w * (rank(L, period) - r)
        return v

    return max(charge(1), charge(-1)) - len(E) + 1


@cache
def nativeRank(H, period):
    return rank({x for x, w in stream(H, 1)}, period)


def examples():
    for period, checks in [(15, (39, 64, 10)), (17, (41, 66, 25))]:
        rows = [tuple(t for t in range(65, 109) if t % 8 == i) for i in range(8)]
        for I in rows:
            assert len(I) <= 6
            assert sum(t % 8 == I[0] % 8 for t in range(65)) <= 9
            assert sum(len({g(t, c) for c in range(256)} - {None}) for t in I) == len(
                stream(I, 1)
            )
        ranks = [nativeRank(I, period) for I in rows]
        surplus = min(
            max(test(E, period) for E in (A, B) if E) - nativeRank(H, period)
            for I in rows
            for H in subs(I)
            if H
            for A in subs(H)
            for B in subs(H)
            if A <= B and set(A) | set(B) == set(H)
        )
        print(period, min(ranks), max(ranks), surplus, flush=True)
        assert (min(ranks), max(ranks), surplus) == checks
        assert surplus > 9


if __name__ == "__main__":
    check()
    examples()
