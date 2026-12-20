from collections import Counter
from copy import copy

from groups import choose, coarse, feasible, last_cost, pack, start
from larger import combined, initial
from singleton import singleton_caps
from tails import geometries


def cut(rec, j, T):
    return max(
        (11 - left if l and j - 1 not in T else 0)
        + (11 - right if r and j + 1 not in T else 0)
        + (11 - w if w else 0)
        for l, r, left, right, opts in rec.layout.rows[j]
        for w, _ in opts
    )


def join(rec, A, T, caps):
    order = [0 if i in A else 1 if i in T else 2 if i in rec.I else 3 for i in range(9)]
    first = [rec.H if i in A else rec.p + len(A) if i in T else 0 for i in range(9)]
    prefix = min(rec.p, combined(rec.layout.rows, caps, first, order))
    d = prefix + len(T)
    for j in rec.I - T:
        first[j] = min(rec.p + len(A), d + (d + last_cost(rec, j, T)) // 10)
    for j in rec.E:
        first[j] = rec.end
        if len(T) == rec.m and not rec.c:
            x = d - rec.a + 1
            first[j] = min(first[j], x + (x + cut(rec, j, T)) // 10)
    if rec.duplicate:
        first[0] = rec.special
        order[0] = 4
    return combined(rec.layout.rows, caps, first, order) >= rec.p


def examine(rec, R0, low=None):
    high = set() if low is None else rec.I - low
    ordinary = set() if low is None else low
    early = ((ordinary, rec.p + 1),)
    if not rec.fits(early):
        return False
    eligible = {i for i in high if rec.fits(early, (({i}, rec.special),))}
    R = R0
    while R:
        fixed = rec.I - set().union(*R)
        if fixed & high:
            return False
        local = singleton_caps(rec, R)
        caps = [
            min(
                rec.H,
                rec.p + 1 if i in ordinary else rec.H,
                rec.p if i in fixed else rec.H,
                local.get(i, rec.H),
            )
            for i in range(9)
        ]
        combined_early = tuple(({i}, caps[i]) for i in rec.I)
        if not rec.fits(combined_early):
            return False
        more = {}
        for A, M in R.items():
            if not rec.known(A, ordinary, fixed) or not feasible(
                A, M, high, R, eligible
            ):
                continue
            allowed = [T for T in M if join(rec, A, T, caps)]
            if allowed:
                more[A] = allowed
        Tset = {T for M in more.values() for T in M}
        valid = {
            T
            for T in Tset
            if not ((T & high) - set().union(*(A for A, M in more.items() if T in M)))
        }
        if not any(len(T) == rec.m for T in valid):
            return False
        smaller = {
            A: good for A, M in more.items() if (good := [T for T in M if T in valid])
        }
        if smaller == R:
            common = frozenset.intersection(*R) & high
            return not (
                not rec.c
                and common
                and (
                    len(common) > 2
                    or not any(rec.fits(combined_early, dup={i}) for i in rec.E)
                )
            )
        R = smaller
    return False


def inspect(rec, R, counts):
    if not examine(rec, R):
        return False
    counts["fixed"] += 1
    for k in range(8):
        for low in choose(rec.I, k):
            if examine(rec, R, low):
                return True
    return False


def search(a, m):
    counts = Counter()
    for rec, bases in coarse(9, 2, a, m):
        counts["profiles"] += 1
        if not start(rec, bases):
            continue
        counts["start"] += 1
        assert all(not start(rec, rec.bases(g)) for g in range(max(0, rec.floor), a))
        R = initial(rec, bases)
        if not inspect(rec, R, counts):
            continue
        counts["survive"] += 1
        print("shape", rec.pos, flush=True)
        for shape, rows in geometries(rec):
            counts["shapes"] += 1
            if pack(rows, [rec.H] * 9, [0] * 9) < rec.p:
                continue
            restricted = copy(rec)
            restricted.layout = copy(rec.layout)
            restricted.layout.rows = rows
            if not restricted.fits():
                continue
            if not start(restricted, restricted.bases(a)):
                continue
            counts["shape_basis"] += 1
            if inspect(restricted, initial(restricted, restricted.bases(a)), Counter()):
                print("remnant", rec.pos, shape, flush=True)
                counts["remnants"] += 1
    print(a, m, dict(counts), flush=True)
    assert not counts["remnants"]


if __name__ == "__main__":
    search(2, 3)
