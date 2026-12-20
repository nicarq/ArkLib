from collections import Counter

from projection import NIL, choose, coarse, pack


def last_cost(rec, j, T):
    sums = []
    for l, r, a, b, _ in rec.layout.rows[j]:
        sums.append(
            (11 - a if l and j - 1 not in T else 0)
            + (11 - b if r and j + 1 not in T else 0)
        )
    return max(sums)


def projected(rec, A, T, low=NIL, fixed=NIL):
    row_cap = rec.p + len(A)
    caps = [0] * 9
    priority = [3] * 9
    for j in T:
        priority[j] = int(j not in A)
        caps[j] = rec.H if j in A else min(rec.H, row_cap)
        if j in low or j in fixed:
            caps[j] = min(caps[j], rec.p + int(j not in fixed))
            priority[j] = 0
    rank = min(rec.p, pack(rec.layout.rows, caps, priority))
    k = rank + len(T)
    for j in rec.I - T:
        cap = k + (k + last_cost(rec, j, T)) // 10
        caps[j] = min(rec.H, row_cap, cap)
        if j in low or j in fixed:
            caps[j] = min(caps[j], rec.p + int(j not in fixed))
        priority[j] = 2
    for j in rec.E:
        caps[j] = min(rec.H, rec.end)
        if j in rec.marked():
            caps[j] = rec.special
            priority[j] = 4
    return pack(rec.layout.rows, caps, priority) >= rec.p


def extensions(rec, A, low=NIL, fixed=NIL):
    for size in range(rec.a, rec.m + 1):
        for more in choose(rec.I - A, size - len(A)):
            T = A | more
            if projected(rec, A, T, low, fixed):
                yield T


def start(rec, bases):
    for A in bases:
        for more in choose(rec.I - A, rec.m - len(A)):
            if projected(rec, A, A | more):
                return True
    return False


def feasible(A, M, high, R, eligible):
    covered = frozenset.union(*M)
    for i in high - A:
        exchange = {j for j in A if A ^ {i, j} in R}
        if not exchange:
            return False
        if i not in covered and not (i in eligible and exchange & eligible):
            return False
    return True


def check(rec, bases, counts):
    assert all(not start(rec, rec.bases(g)) for g in range(max(0, rec.floor), rec.a))
    for size in range(rec.layout.h + 1):
        for low in choose(rec.I, size):
            ordinary = ((low, rec.p + 1),)
            if not rec.fits(ordinary):
                continue
            counts["masks"] += 1
            R = {A: list(extensions(rec, A, low)) for A in bases if rec.known(A, low)}
            R = {A: M for A, M in R.items() if M}
            high = rec.I - low
            if not R or high - frozenset.union(*R):
                continue
            counts["union"] += 1
            eligible = {i for i in rec.I if rec.fits(ordinary, (({i}, rec.special),))}

            while True:
                smaller = {
                    A: M for A, M in R.items() if feasible(A, M, high, R, eligible)
                }
                if smaller == R:
                    break
                R = smaller
            if not R or high - frozenset.union(*R):
                continue
            counts["extra"] += 1
            common = frozenset.intersection(*R) - low
            if not rec.c and len(common) > len(rec.E):
                continue
            if (
                not rec.c
                and common
                and not any(rec.fits(ordinary, dup={i}) for i in rec.E)
            ):
                continue
            counts["residual"] += 1
            print("survivor", rec.pos, sorted(low), len(R), flush=True)


def search(n, e, a, m):
    counts = Counter()
    for rec, bases in coarse(n, e, a, m):
        counts["profiles"] += 1
        if not start(rec, bases):
            continue
        counts["maximal"] += 1
        check(rec, bases, counts)
    print("groups", n, e, a, m, dict(counts), flush=True)
    return counts["residual"]


if __name__ == "__main__":
    assert 6 * 4 * 512 * 5**9 * 9 * 4 * 128 * 128 < 2**54
    total = 0
    for n, e in [(8, 1), (8, 2), (9, 2)]:
        h = n - e
        for a in range(h - 3, 0, -1):
            for m in range(h - 1, a, -1):
                if n == 9 and a > 1 and m <= min(a + 2, 5):
                    continue
                total += search(n, e, a, m)
    print("remaining", total, flush=True)
    assert total == 0
