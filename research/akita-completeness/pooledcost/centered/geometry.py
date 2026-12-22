from collections import Counter, namedtuple
from functools import cache
from itertools import permutations, product

BLOCKS = (0, 1, 2, 3, 4, 5, 10, 11)
Piece = namedtuple("Piece", "n e full")
Q = 2**32 - 99
FEE = 450


def g(n):
    return (8 * n + 10) // 11


def bits(f):
    return 256 * (24 * f - g(f))


def loss(n, f):
    return 256 * min(32 * g(n), 3 * (11 * g(n) - 8 * f))


def geometry(b):
    rows = [[] for _ in range(110)]
    lo = 64 * b // 3
    hi = (64 * b + 63) // 3
    for i in range(1024):
        pieces = []
        for u in range(11):
            k = 16768 + 11 * i + u
            r, j = divmod(k, 256)
            keep = [d for d in range(3) if (3 * j + d) // 64 == b]
            if keep:
                pieces.append((u, r, j, keep))
        if not pieces:
            continue
        (r,) = {t[1] for t in pieces}
        n = len(pieces)
        e = sum(0 in t[3] for t in pieces)
        full = tuple(t[2] - lo for t in pieces if len(t[3]) == 3)
        for d, slots in [
            (n, [t[0] for t in pieces]),
            (len(full), [t[0] for t in pieces if len(t[3]) == 3]),
        ]:
            assert slots == list(range(d)) or slots == list(range(11 - d, 11)), (
                b,
                i,
                d,
                slots,
            )
            layers = [k for u in slots for k in range(8 * u, 8 * u + 8)]
            groups = {k // 11 for k in layers}
            assert len(groups) == g(d)
            if d <= 5:
                assert groups <= set(range(4)) or groups <= set(range(4, 8))
            else:
                assert set(range(44)) <= set(layers) or set(range(44, 88)) <= set(
                    layers
                )
        if not e:
            assert len(pieces) == 1 and pieces[0][0] == 10 and pieces[0][2] == lo
        rows[r].append(Piece(n, e, full))
    for r, row in enumerate(rows):
        if row:
            assert all(16768 <= 256 * r + j < 28032 for j in range(lo, hi + 1))
    return tuple(sorted(tuple(row) for row in rows if row))


@cache
def extension(active, idx, threshold):
    n, _, full = active[idx]
    assert g(n) == 8
    rest = active[:idx] + active[idx + 1 :]
    best = 0
    for inc in product(range(3), repeat=len(rest)):
        for dims in range(max(inc, default=0), sum(inc) + 1):
            pay = 0
            for order in permutations(range(len(rest))):
                entropy = bits(len(full))
                for k, j in enumerate(order):
                    new = inc[j] if k == 0 else dims - inc[order[0]]
                    value = bits(len(rest[j].full))
                    entropy += (0, min(32768, value), value)[new]
                pay = max(pay, entropy)
            if pay <= threshold:
                column = 256 * sum(g(p.n) for p, e in zip(rest, inc) if e > 0)
                best = max(best, 2048 + min(1024 * dims, column))
    return best


def cap(rows, w):
    threshold = 3 * w + FEE
    rank = 0
    missing = 0
    positions = Counter()
    shifted = 0
    for row in rows:
        ps = [piece for piece in row if bits(len(piece.full)) <= threshold]
        if not ps:
            continue
        slack = sum(loss(n, len(f)) for n, e, f in ps)
        missing += FEE + slack
        shifted += 64 * sum(g(p.n) < 8 for p in ps)
        positions.update({j for n, e, f in ps for j in f})
        best = 0
        for choice in range(1, 1 << len(ps)):
            active = tuple(p for j, p in enumerate(ps) if (choice >> j) & 1)
            total = 256 * sum(g(n) for n, e, f in active)
            lost = sum(loss(n, len(f)) for n, e, f in active)
            rowcap = min(total, (threshold + lost) // 32)
            for idx, anchor in enumerate(active):
                if g(anchor.n) == 8:
                    rowcap = min(rowcap, extension(active, idx, threshold))
            best = max(best, rowcap)
        rank += best
    packed = sum(
        min(2048, max(0, w - 2048 * j)) * cnt
        for j, cnt in enumerate(sorted(positions.values(), reverse=True))
    )
    return shifted + min(rank, (3 * packed + missing) // 32)


def verify(rows):
    assert len(rows) == 44 and max(map(len, rows)) <= 3
    pieces = [p for row in rows for p in row]
    Dmax = sum(256 * g(p.n) for p in pieces)
    Dplus = Dmax + 64 * sum(g(p.n) < 8 for p in pieces)
    Dedge = sum(256 * g(p.n) + 64 for p in pieces if not p.full)
    assert sum(not p.e for p in pieces) <= 4
    assert Dedge // 5 <= 512 and bits(1) > 3 * 512 + FEE
    assert 129 + 8 * 512 - bits(1) + 1 < -98
    calls = 0
    failures = []
    intervals = [(513, Dplus // 5)]
    while intervals:
        a, b = intervals.pop()
        calls += 1
        if cap(rows, b) < 5 * a:
            continue
        if a == b:
            failures.append((a, cap(rows, a)))
        else:
            mid = (a + b) // 2
            intervals.extend([(a, mid), (mid + 1, b)])
    assert not failures, (
        len(failures),
        failures[:3],
        failures[-3:],
        max(failures, key=lambda v: v[1] - 5 * v[0]),
    )
    print(
        f"{len(pieces)} pieces, D <= {Dmax}, D+ <= {Dplus}, D+edge <= {Dedge}, pass in {calls} bisection nodes"
    )
    return Dmax


if __name__ == "__main__":
    layouts = {b: geometry(b) for b in BLOCKS}
    assert all(row == layouts[b % 3] for b, row in layouts.items())
    Dmax = max(verify(layouts[b]) for b in range(3))
    assert 99 * Dmax < 2**31
    print("covered blocks", BLOCKS)
