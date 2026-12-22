from fractions import Fraction as F
from math import ceil

import stronger as U
from scan import status, value
from totalcost import score

from high import high

A = high(4)
H = high(7)


def run():
    U.score = score
    arr = sorted(U.gains(False))
    full = list(U.gains(True))
    print("scanned", len(arr), len(full), "eight min", min(full))
    top = (min(full)[0],)
    cases = 0
    checked = 0
    cache = {}
    for v, i, r, tag, _ in arr:
        if v > top[0]:
            break
        c = status(i, -1, r, tag)
        base = value(c)
        assert base >= v
        if base > top[0]:
            continue
        cases += 1
        key = i, r % 8, r < 27, r < 55, tag, r == 0
        use = r != 0 and i % 128 >= 3
        potential = c + ([(A, 1 << 52), (H, 1 << 55)] if use else [])
        t = value(potential)
        if (16768 + 11 * i) // 256 == (16778 + 11 * i) // 256 <= 81:
            pot = potential + [(9519, 1 << 24)]
        else:
            pot = potential
        if max(q for q, m in pot if m & U.PARTIAL) == 1812:
            pot = pot + [(2966, 1 << 52)]
        t1 = value(pot)
        if key not in cache:
            poss = []
            for j in range(i + 1, 1024):
                z = value(status(i, j, r, tag))
                if use and j % 128 >= 3:
                    z = value(status(i, j, r, tag) + [(A, 1 << 52), (H, 1 << 55)])
                poss.append((z, j))
            cache[key] = min(poss, default=(10**9, -1))
            checked += 1023 - i
        t2, j = cache[key]
        top = min(top, (t1, "one", i, r, tag), (t2, "many", i, r, tag, j))
        print(
            "case", i, r, tag, "base", base, "extra", t, "single", t1, "second", t2, j
        )
    g = top[0]
    print("cases", cases, "others", checked, "minimizer", top)
    loss = U.FIRST * g + U.SECOND * 16 * sum(v for _, v in U.A1)
    print(
        "gain",
        g,
        "loss",
        float(loss),
        "raw",
        ceil(U.C - g + loss),
        "selected",
        ceil((U.C - g + loss / U.P0) / U.P1),
    )
    p0 = 1 - F(525779, 10**9)
    p1 = 1 - F(17272, 10**14)
    print("tight selected", ceil((U.C - g + loss / p0) / p1))


if __name__ == "__main__":
    run()
