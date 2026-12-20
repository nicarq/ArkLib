from itertools import combinations

from check import all_masks, source
from interior_projection import INSIDE, packed

for n, e in [(8, 1), (8, 2), (9, 2)]:
    h = n - e
    width = 4 * (2 * n - e)
    m = (0, 10, 17)[e]
    count = 0
    for rowlist in all_masks(n, e):
        rows = frozenset(rowlist)
        for b in range(23, 29):
            allowed = [a for a in source(b) if a.keys() <= rows]
            spots = {
                i
                for i in rows & INSIDE
                if any(i in a and len(a[i]) == 1 for a in allowed)
            }
            for s in range(1, len(spots) + 1):
                for thin in combinations(spots, s):
                    rest = rows - set(thin)
                    upper = ((n - s) * width + s + m - 11 * (7 * h - 3 * s)) // (
                        11 - n + s
                    )
                    for o in range(upper + 1):
                        H = width + o
                        p = 7 * h - 3 * s + o
                        for k in range(4):
                            best = packed(rows, b, k, o, [(set(thin), 1), (rest, H)])
                            count += 1
                            assert best < p
    print("rows", n, "endpoints", e, "layouts checked", count)
print("single-slot cases excluded")
