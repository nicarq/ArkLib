"""Concrete roots with one unit per root row, each on its own setup column.

For root row i put M[i, k_i] = 1 with distinct k_i < 640 and every other digit
of row i zero, so T0[i] = U[k_i]. The observed native groups of a piece are
then coordinates of one setup entry. Pieces in different S1 rows are
independent, the dimension D is the sum of the piece dimensions, and the
projection of a setup row a is the sum over the pieces placed on it. That
projection is a coordinate subspace made of whole 128-coefficient chunks, so
its part inside either pair subspace has exactly half its dimension and the
64-shift of foldlaw adds nothing: the list bound is list_bits(d_a).

The script evaluates, for such roots, the foldlaw routes with the root's own
losses and row count, and the private-row route of respcol.md.
"""
import os
import sys
from collections import Counter, defaultdict
from itertools import combinations

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "foldlaw"))
from coverage import Piece, entropy, groups, list_bits, window  # noqa: E402

SLACK = 130


def pieces(b):
    """S1 row -> list of (root row i, slots, readable slots)."""
    planes = defaultdict(set)
    for k in range(1024*b, 1024*(b+1)):
        planes[k//48].add(k//16 % 3)
    rows = defaultdict(dict)
    for k in range(16768, 28032):
        if k % 256 in planes:
            i = (k-16768)//11
            n, e = rows[k//256].get(i, (0, 0))
            rows[k//256][i] = (n+1, e+(0 in planes[k % 256]))
    out = {r: [(i, n, e) for i, (n, e) in sorted(v.items())] for r, v in rows.items()}
    assert tuple(sorted(tuple(sorted(Piece(n, e) for _, n, e in v)) for v in out.values())) == window(b)
    return out


def dim(n):
    return 256*groups(n)


def bits(n, e):
    return 32*dim(n)-Piece(n, e).loss()


def largest(rate):
    lo, hi = -1, 131072
    while lo < hi:
        mid = (lo+hi+1)//2
        if list_bits(mid)+SLACK <= rate:
            lo = mid
        else:
            hi = mid-1
    return lo


def old_rate(chosen):
    """Best foldlaw rate for the root: one image, j rows with an unknown offset, all rows."""
    live = {r: v for r, v in chosen.items() if any(e for _, _, e in v)}
    if not live:
        return 0
    h = max(e for v in live.values() for _, _, e in v)
    per_row = sorted((sum(bits(n, e) for _, n, e in v) for v in live.values()), reverse=True)
    best = (entropy(h)-1)//2
    total = 0
    for j, x in enumerate(per_row, 1):
        total += x
        best = max(best, (total-1)//(j+1 if j < len(per_row) else j))
    return best


def new_rate(chosen):
    return max((sum(bits(n, e) for _, n, e in v) for v in chosen.values()), default=1)-1


def spread(chosen, count, need):
    """Place the pieces on `count` setup rows so that each projection is at least `need`."""
    sizes = sorted(((dim(n), i) for v in chosen.values() for i, n, _ in v), reverse=True)
    load, where = [0]*count, {}
    for size, i in sizes:
        a = min(range(count), key=load.__getitem__)
        load[a] += size
        where[i] = a
    return (load, where) if min(load) >= need and len(sizes) <= 64*count else (None, None)


def options(row):
    for size in range(len(row)+1):
        yield from (list(c) for c in combinations(row, size))


def capped(rows, cap):
    """Per S1 row the subset of pieces with entropy at most cap and the largest dimension."""
    chosen = {}
    for r, row in rows.items():
        best = max((o for o in options(row) if sum(bits(n, e) for _, n, e in o) <= cap),
                   key=lambda o: sum(dim(n) for _, n, _ in o))
        if best:
            chosen[r] = best
    return chosen


def summary(chosen):
    return sum(dim(n) for v in chosen.values() for _, n, _ in v)


def report():
    for name, b, keep in (("0 3", 0, 3), ("1 2 4 5 10 11", 1, 2)):
        rows = pieces(b)
        caps = sorted({sum(bits(n, e) for _, n, e in o) for row in rows.values() for o in options(row)})
        print("blocks", name, "S1 rows", len(rows), "pieces", sum(map(len, rows.values())))
        print(" row_cap D live_rows old_rate private_rate paid_v_private rows_above")
        worst = None
        for cap in caps[1:]:
            chosen = capped(rows, cap)
            d = summary(chosen)
            ro, rn = old_rate(chosen), new_rate(chosen)
            v = largest(rn)
            f = min(10, d//(v+1))
            print(" ", cap, d, len(chosen), ro, rn, v, f)
            if worst is None or (f, d/(v+1)) > (worst[0], worst[2]/(worst[3]+1)):
                worst = (f, cap, d, v, chosen)
        f, cap, d, v, chosen = worst
        print(" private-row route: exact maximum over this family of rows above the paid projection", f,
              "-> rows kept", 10-f, "; foldlaw keeps", keep)
        print(" attained at row cap", cap, "D", d, "paid v", v, "ratio D/(v+1) = %.3f" % (d/(v+1)))
        load, where = spread(chosen, f, v+1)
        print(" placement on", f, "setup rows found:", load is not None, "projections", load)
        if load:
            h = max(e for x in chosen.values() for _, _, e in x)
            print(" h", h, "live S1 rows", len(chosen), "pieces (slots, readable): count",
                  dict(sorted(Counter((n, e) for x in chosen.values() for _, n, e in x).items())))
            print(" failing inequality: list bits + 130 =", list_bits(min(load))+SLACK, "> best rate",
                  max(old_rate(chosen), new_rate(chosen)))
            print(" root rows i -> setup row:", " ".join(f"{i}:{a}" for i, a in sorted(where.items())))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    report()
