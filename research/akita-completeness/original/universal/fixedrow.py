from fractions import Fraction as Q
from functools import cache
from itertools import combinations

assert __debug__
SHIFT = 2
N = 11 - SHIFT
D = 2048
MOD = 2**32 - 99
SLOTS = range(N)


@cache
def chunks(side, j):
    start = (j + side * SHIFT) * 8
    return tuple((side, t // 11, t % 11) for t in range(start, start + 8))


@cache
def groups(side, j):
    return frozenset((i, g) for i, g, _ in chunks(side, j))


@cache
def choices(anchor):
    result = []
    for k in SLOTS:
        if k in anchor:
            continue
        hold = frozenset().union(*(groups(i, j) for j in (*anchor, k) for i in (0, 1)))
        for t in SLOTS:
            if t in anchor or t == k:
                continue
            for i in (0, 1):
                frozen = hold | groups(1 - i, t)
                for _, r in groups(i, t) - frozen:
                    h = sum(3 - int(b == 10) for _, g, b in chunks(i, t) if g == r)
                    assert h >= 2
                    code = 0
                    for j, g in frozen:
                        a, v = (j, g - r) if i == 0 else (1 - j, r - g)
                        code |= 1 << (8 * a + v % 8)
                    result.append((i, k, t, code))
    return result


def paired(tests):
    F, G = set(), set()
    for i, _, _, mask in tests:
        if i == 0:
            F.add(mask)
        else:
            G.add(mask)
    return any(not (x & y) for x in F for y in G)


def available(t):
    for size in range(3):
        for a in combinations(SLOTS, size):
            c = {t[j] for j in a}
            if len(c) != size or 0 in c:
                continue
            for v in choices(a):
                _, k, w, _ = v
                if size == 2 or (t[k] in c | {0} and t[w] in c | {0}):
                    yield v


def verify():
    close = {a for a in combinations(SLOTS, 2) if a[1] - a[0] <= 2}
    assert len(close) == 15
    for a in close:
        assert paired(choices(a))
    seen = [0, 0, 0]

    def visit(t):
        if len(t) == N:
            assert paired(available(t))
            seen[min(2, max(t))] += 1
            return
        for i in range(max(t, default=0) + 2):
            if i != 0 and any(j and i != j for j in t[-2:]):
                continue
            visit(t + (i,))

    visit(())
    assert seen == [1, 511, 383]
    print("independent nearby pairs", len(close), "remaining types", seen)
    for h in range(2, 49):
        assert 3 * (2 * h + 3) * D + 2000 <= 31 * h * 1024
    assert Q(2**32, MOD) ** (3 * D) < Q(1001, 1000)
    pivot = Q(8 ** (10 * D), MOD**D)
    assert pivot < Q(1, 2**4095)
    raw = Q(2**32, MOD) ** 256 / 2**256
    cost = 65 * 36 * 2 * (Q(256, 2**187) + Q(3, 2**2000) + 4 * pivot + raw)
    assert cost < Q(1, 2**166)
    print("exception in units of 2^-158", float(cost * 2**158))


if __name__ == "__main__":
    verify()
