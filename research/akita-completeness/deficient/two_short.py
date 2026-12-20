from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb

from check import all_masks, columns, source


def profiles(rows, b, band):
    K = columns(rows, band)
    labels = [a for a in source(b) if a.keys() <= rows]
    result = []
    for i in range(9):
        single = [a[i] for a in labels if i in a and len(a) == 1]
        complete = sorted(len(t - K) for t in single if len(t) == 11)
        cuts = [s for s in single if len(s) < 11]
        assert len(cuts) <= 1
        left = next((a[i] for a in labels if i in a and i - 1 in a), None)
        right = next((a[i] for a in labels if i in a and i + 1 in a), None)

        def clipped(neighbor):
            return 0 < neighbor < 8

        cells = []
        for take_l, take_r in product(range(2), repeat=2):
            if (take_l and left is None) or (take_r and right is None):
                continue
            occupied = []
            if take_l:
                occupied.append((i - 1, left))
            if take_r:
                occupied.append((i + 1, right))
            off = sum(len(s - K) for _, s in occupied)
            whole = sum(len(s) for _, s in occupied)
            later = sum(len(s) for j, s in occupied if not clipped(j))
            costs = []
            for tail in [set()] + cuts:
                total = off + len(tail - K)
                options = [total]
                for a in complete:
                    total += a
                    options.append(total)
                costs.append((len(tail), tuple(options)))
            cells.append((take_l, take_r, whole, later, costs))
        result.append((i, i in rows, cells))
    return result


def capacity(table, o, H, p, a, u, limit, duplicate):
    from bisect import bisect_right

    low = min(H, p + 1)
    end = min(H, p + a + 5 * u)
    t = (H + 20) // 11
    special = t + 1 + (t + 21) // 10
    states = {(0, 0, 0): 0}
    for i, active, cells in table:
        middle = 0 < i < 8
        nxt = {}
        for l, r, width, later, fees in cells:

            def maximum(cap, fees=fees):
                result = -100
                for cut, off in fees:
                    if cap < cut or off[0] > o:
                        continue
                    best = min((cap - cut) // 11, bisect_right(off, o) - 1)
                    result = max(result, best + int(bool(cut)))
                return result

            opts = []
            if active and middle:
                opts.append((0, 0, maximum(low - width)))
                if limit:
                    opts.append((1, 0, maximum(H - width)))
                if duplicate:
                    opts.append((0, 1, maximum(special - later)))
            else:
                opts = [(0, 0, maximum(end - later))]
            for (carry, heavy, dup), num in states.items():
                if carry != l:
                    continue
                for x, y, z in opts:
                    if heavy + x > limit or dup + y > duplicate or z < 0:
                        continue
                    key = r, heavy + x, dup + y
                    nxt[key] = max(nxt.get(key, -1), num + r + z)
        states = nxt
    return max(v for (r, x, y), v in states.items() if r == 0 and y == duplicate)


def search():
    for n, e in [(8, 1), (8, 2), (9, 2)]:
        h = n - e
        a = h - 1
        k = 4 * (2 * h + e)
        m = (0, 10, 17)[e]
        count = Counter()
        for vals in all_masks(n, e):
            rows = set(vals)
            for b in range(23, 29):
                for band in range(4):
                    table = profiles(rows, b, band)
                    for o in range((n * k + m - 77 * a) // (11 - n) + 1):
                        H = k + o
                        top = (n * H + m) // 11
                        if top < 7 * a + o:
                            continue
                        bound = capacity(table, o, H, H, 0, 0, h, 0)
                        count["layouts"] += 1
                        for p in range(7 * a + o, min(top, bound) + 1):
                            for u in range(1 + (e == 2)):
                                for credit in range(u, e + 1):
                                    if p < 7 * a + o + 4 * credit - u:
                                        continue
                                    free = (
                                        e
                                        if not credit
                                        else 2
                                        if e == 1
                                        else 3
                                        if u and credit == 1
                                        else 4
                                    )
                                    for dup in (0, 1):
                                        limit = min(h - 1, free + dup)
                                        count[dup] += 1
                                        best = capacity(
                                            table, o, H, p, a, u, limit, dup
                                        )
                                        assert best < p, (
                                            n,
                                            e,
                                            b,
                                            band,
                                            rows,
                                            o,
                                            p,
                                            u,
                                            credit,
                                            dup,
                                            best,
                                        )
        print("result", n, e, count, flush=True)


if __name__ == "__main__":
    q = 2**32 - 99
    B3 = F(4310388124879127346294362976003323888, q**4)
    assert B3**256 * 2**1600 < 1
    assert B3**128 * 2**800 < 1
    assert comb(768, 255) * 8 ** (1535 + 768) * 2**570 < q**256
    assert 6 * 4 * 512 * 4**9 * 9 * 4 * 128 < 2**45
    print("boundary slot projection cost below 2^-570")
    search()
    print("every one-dependency case excluded")
