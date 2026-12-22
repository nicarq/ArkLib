from os import environ
import sys
from itertools import product
from pathlib import Path
from fractions import Fraction as F
from math import ceil
from lift import src

sys.path.insert(0, str(src / "pooledcost/lastrow"))
import price
from slice_check import budget, cells, fee


def menus(b):
    out = []
    for c, w, t in cells(b):
        if w < 5:
            continue
        a, y = budget(w, t)
        out.append((3 * c % 64, fee(a, y)))
    return tuple(out)


MENU = tuple(menus(b) for b in range(8))


def solve(one, multi):
    worst = {}
    for a in range(1, 256):
        r = tuple(i for i in range(8) if a >> i & 1)
        d = len(set(j % 4 for j in r))
        if d > 2:
            continue
        strong = set(r) | ({5} if 3 not in r or 4 not in r else set())
        T = {(28 + 8 * k + v) % 64 for k in strong for v in range(8)}
        possible = price.choices(r)
        for full in (False, True):
            if full and not all(possible):
                continue
            rates = price.group_prices(one, multi, full, r)
            sums = []
            for b, V in enumerate(possible):
                if not V:
                    continue
                f = 153 if full or b >= 2 else 152
                F0 = {3 * c % 64 for c in range(f, f + 32)}
                used = range(8) if full else [b]
                opt = {q: v for j in used for q, v in MENU[j]}

                def column(m, g):
                    return rates[int(g in m) + 2 * int((g ^ 32) in m)][g % 32]

                def value(i):
                    existing = T | {(33 * i + 3 * u) % 64 for u in range(11)}
                    z = 0
                    new = []
                    for g in sorted(F0):
                        baseline = column(existing, g)
                        optional = ({g, g ^ 32} & opt.keys()) - existing
                        candidates = [(baseline, ())]
                        for q in optional:
                            candidates.append(
                                (column(existing | {q}, g) + opt[q], (q,))
                            )
                        if len(optional) == 2:
                            candidates.append(
                                (
                                    column(existing | optional, g)
                                    + sum(opt[j] for j in optional),
                                    tuple(sorted(optional)),
                                )
                            )
                        cost, chosen = min(candidates)
                        new.extend(chosen)
                        z += cost
                    return z, i, b, tuple(new)

                sums.append(max(map(value, V)))
            chosen = (min if full else max)(sums)
            key = full, d, len(r)
            worst[key] = max(worst.get(key, ()), (chosen[0], r, *chosen[1:]))
    return worst


def verify():
    one, multi = price.prices(Path(environ["TARIFF"]))
    print("mark variants and fees", MENU)
    worst = solve(one, multi)
    for k in sorted(worst):
        print(k, worst[k])
    large = 99403674103
    common = price.additive(0)
    top = common + max(large, max(x[0] for x in worst.values()))
    ratio = F(5000000001, 5000000000)
    b = ceil(ratio * (top - price.FLOOR) + (price.S - price.FLOOR) * F(216, 10**12))
    k = F(price.S - price.FLOOR, 8)
    v = F(1000, 199) / price.GAP * (price.S - price.DEBIT * (k - F(b, 8)))
    print("price", top, "error budget", b, "billionths", ceil(10**9 * v))
    assert ceil(10**9 * v) < 11816314924


if __name__ == "__main__":
    verify()
