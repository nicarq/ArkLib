from bisect import bisect_right
from collections import Counter
from itertools import combinations

from check import all_masks
from two_short import capacity, profiles


def prepared(table, o):
    rows = []
    for i, active, cells in table:
        cuts = {(l, r): w for l, r, w, _, _ in cells}
        left = cuts.get((1, 0), 0)
        right = cuts.get((0, 1), 0)
        choices = []
        for l, r, _, _, fees in cells:
            opts = [(x, bisect_right(off, o) - 1) for x, off in fees if off[0] <= o]
            if opts:
                choices.append((l, r, l * left, r * right, opts))
        rows.append(choices)
    return rows


def pack(rows, caps, stage):
    dp = [0, -1000]
    for i, choices in enumerate(rows):
        nxt = [-1000, -1000]
        for l, r, a, b, opts in choices:
            cap = caps[i]
            if a and stage[i] <= stage[i - 1]:
                cap -= a
            if b and stage[i] <= stage[i + 1]:
                cap -= b
            for cut, count in opts:
                if cut <= cap:
                    val = min(count, (cap - cut) // 11)
                    nxt[r] = max(nxt[r], dp[l] + val + r + int(bool(cut)))
        dp = nxt
    return dp[0]


def refine(rows, o, p, H, a, heavy, du, kind, interiors):
    t = (H + 20) // 11
    special = t + 1 + (t + 21) // 10
    for high in combinations(interiors, heavy):
        for late in combinations(interiors - set(high), du):
            caps = [p + 1] * 9
            phase = [0] * 9
            for i in high:
                caps[i] = H
            for i in late:
                caps[i] = special
                phase[i] = 1
            for i in (0, 8):
                caps[i] = min(H, p + a)
                phase[i] = 3
            if pack(rows, caps, phase) < p:
                continue
            if kind == "endpoint":
                caps[0] = special
                phase[0] = 4
                if pack(rows, caps, phase) >= p:
                    return False
            if kind == "pure":
                able = 0
                for i in high:
                    caps[i] = min(H, p + a + 3)
                    phase[i] = 2
                    able += pack(rows, caps, phase) >= p
                    caps[i] = H
                    phase[i] = 0
                if able >= heavy - du:
                    return False
    return True


def search():
    for n, e in [(8, 1), (8, 2), (9, 2)]:
        h = n - e
        a = h - 2
        k = 4 * (2 * h + e)
        m = (0, 10, 17)[e]
        count = Counter()
        last = []
        for vals in all_masks(n, e):
            live = set(vals)
            interiors = live - {0, 8}
            for b in range(23, 29):
                for band in range(4):
                    table = profiles(live, b, band)
                    for o in range((n * k + m - 77 * a) // (11 - n) + 1):
                        H = k + o
                        upper = min(
                            (n * H + m) // 11, capacity(table, o, H, H, 0, 0, h, 0)
                        )
                        count["layouts"] += 1
                        if upper < 7 * a + o:
                            continue
                        rows = prepared(table, o)
                        for p in range(7 * a + o, upper + 1):
                            count["p"] += 1
                            for u, credit, limit, kind in (
                                (0, 0, e, "pure"),
                                (0, 1, 2 if e == 1 else 3, "pure"),
                                (0, 1, 3, "endpoint"),
                                (0, 2, 4, "two"),
                                (1, 1, 1, "increment"),
                            ):
                                if e == 1 and (u or credit == 2 or kind == "endpoint"):
                                    continue
                                if p < 7 * a + o + 4 * credit - u:
                                    continue
                                for du in range(3):
                                    heavy = min(a, limit + du)
                                    if capacity(table, o, H, p, a, u, heavy, du) < p:
                                        continue
                                    count[kind] += 1
                                    if kind == "two":
                                        assert (
                                            du == 0
                                            and n == 9
                                            and e == 2
                                            and p == 7 * a + o + 8
                                        )
                                        assert (
                                            capacity(
                                                table, o, H, p, a, u, heavy - 1, du
                                            )
                                            < p
                                        )
                                        assert 11 * p > n * (48 + o) + m
                                        last.append((b, band, o, p))
                                        continue
                                    assert not u
                                    if kind == "pure":
                                        assert limit + du == heavy
                                        assert (
                                            capacity(
                                                table, o, H, p, a, u, heavy - 1, du
                                            )
                                            < p
                                        )
                                    assert refine(
                                        rows, o, p, H, a, heavy, du, kind, interiors
                                    ), (n, e, b, band, o, p, u, credit, limit, du, kind)
        print("result", n, e, count, flush=True)
        if last:
            print("two endpoint equality cases", last)


if __name__ == "__main__":
    assert 6 * 4 * 512 * 5**9 * 9 * 4 * 128 < 2**48
    search()
