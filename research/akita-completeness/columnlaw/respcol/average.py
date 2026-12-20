"""Worst case of the all-rows route over the one-unit roots of family.py.

For every number K of live S1 rows and every value of D the dynamic programme
finds the smallest total entropy. The all-rows rate is that total over K, and
the count of setup rows that can exceed the paid projection is D // (v+1).
The root attaining the maximum is rebuilt and all routes are evaluated on it.
"""
from collections import Counter

from family import (bits, dim, largest, list_bits, new_rate, old_rate, options,
                    pieces, spread, SLACK)


def table(rows):
    best, back = {(0, 0): 0}, []
    for r, row in rows.items():
        moves = [(any(e for _, _, e in o), sum(dim(n) for _, n, _ in o)//256,
                  sum(bits(n, e) for _, n, e in o), o) for o in options(row) if o]
        new, came = dict(best), {}
        for (k, j), total in best.items():
            for live, step, gain, o in moves:
                key = (k+live, j+step)
                if new.get(key, total+gain+1) > total+gain:
                    new[key] = total+gain
                    came[key] = ((k, j), o)
        best = new
        back.append((r, came))
    return best, back


def rebuild(back, key):
    chosen = {}
    for r, came in reversed(back):
        if key in came:
            key, o = came[key]
            chosen[r] = o
    assert key == (0, 0)
    return chosen


def evaluate(chosen):
    dp = sum(dim(n) for v in chosen.values() for _, n, _ in v)
    ro, rn = old_rate(chosen), new_rate(chosen)
    vo, vn = largest(ro), largest(rn)
    return min(10, dp//(vo+1)), min(10, dp//(vn+1)), dp, ro, rn, vo, vn


def report():
    for name, b in (("0 3", 0), ("1 2 4 5 10 11", 1)):
        rows = pieces(b)
        best, back = table(rows)
        cache, states, top = {}, [], 0
        for (k, j), total in sorted(best.items()):
            if not k:
                continue
            rate = (total-1)//k
            if rate not in cache:
                cache[rate] = largest(rate)
            fails = min(10, 256*j//(cache[rate]+1))
            top = max(top, fails)
            states.append((fails, k, j))
        print("blocks", name, "all-rows route alone: max rows above the paid projection", top,
              "over", len(states), "states (live rows, D)")
        # every state that the all-rows route leaves at the maximum is rebuilt and all routes evaluated
        found = None
        count = 0
        for fails, k, j in states:
            if fails < top:
                continue
            count += 1
            chosen = rebuild(back, (k, j))
            e = evaluate(chosen)
            if found is None or (e[0], e[1]) > (found[0][0], found[0][1]):
                found = (e, chosen)
        e, chosen = found
        print(" rebuilt", count, "roots; the one with most rows above the paid projection under all foldlaw routes:")
        print(" pieces (slots, readable): count", dict(sorted(Counter((n, x) for v in chosen.values() for _, n, x in v).items())))
        print(" D", e[2], "live rows", len(chosen), "h", max(x for v in chosen.values() for _, _, x in v))
        print(" foldlaw routes with the root's own losses: rate", e[3], "paid v", e[5], "rows above", e[0])
        print(" private-row route: rate", e[4], "paid v", e[6], "rows above", e[1])
        load, where = spread(chosen, e[0], e[5]+1)
        print(" placement on", e[0], "setup rows:", load)
        if load:
            print(" failing inequality per row: list bits + 130 =", [list_bits(x)+SLACK for x in load], "> rate", e[3])
            print(" rows still above the private-row projection:", sum(x > e[6] for x in load))
            print(" root rows i -> setup row:", " ".join(f"{i}:{a}" for i, a in sorted(where.items())))


if __name__ == "__main__":
    report()
