from os import environ
import sys
from pathlib import Path
from math import ceil
from fractions import Fraction as F
from lift import src

sys.path.insert(0, str(src / "pooledcost/lastrow"))
import price
from slice_check import budget


def budget_options(B):
    choices = {}
    for b in B:
        cell = {}
        for t in range(11):
            c = (128 * 2048 + (256 + 2048) * 11 + (11 * b + t) * 256) // 2048
            cell[c] = cell.get(c, []) + [t]
        for c, d in cell.items():
            if len(d) < 5:
                continue
            x, y = budget(len(d), int(10 in d))
            f = ceil(14246000 * (x * x + F(y * y, 425 * (425 * 425 - 157352))))
            choices[48 * c % 1024 // 16] = f
    return choices


def options(n):
    if not n:
        return [frozenset()]
    a, *b = n
    t = options(b)
    return t + [x | {a} for x in t]


def check():
    one, multi = price.prices(Path(environ["TARIFF"]))
    large = max(
        sum(n * multi[k][0] for k, n in cells.items())
        for (_, d, _, _, _), cells in price.layouts()
        if d >= 3
    )
    assert large == 99403674103
    print("three or four residues", large)
    cases = 0
    worst = 0
    all_cost = {}
    for mask in range(1, 256):
        A = {j for j in range(8) if mask & (1 << j)}
        d = len({r % 4 for r in A})
        if d >= 3:
            continue
        allowed = [
            (i // 128, i % 64)
            for i in range(1024)
            if all(
                j % 8 in A or j == 109
                for j in {(16768 + 11 * i + t) // 256 for t in range(11)}
            )
        ]
        occupied = {j for j in range(64) if ((j - 28) % 64) // 8 in A}
        for full in (False, True):
            if full and len({b for b, _ in allowed}) != 8:
                continue
            prices = {}
            for edge in [153] if full else [152, 153]:
                table = {}
                for j in range(512):
                    band = next(i for i, n in enumerate((80, 240, 272, 512)) if j < n)
                    p = 171 * (j - 2) % 512
                    live = any((p + 512 * k - 15808) // 128 % 8 in A for k in range(2))
                    basis = (p // 32 - min(A)) % (8 if len(A) == 1 else 4) == 0
                    idx = (171 * j % 512) // 16
                    side = next(
                        3 * c % 64 for c in range(edge, edge + 32) if 3 * c % 32 == idx
                    )
                    for x in (False, True):
                        kind = (
                            -1
                            if x
                            else 1
                            if full
                            else 2
                            if j in range(384, 430, 3)
                            else 0
                        )
                        for y in (False, True):
                            val = (
                                one[len(A), live, basis, band, int(x) + int(y), kind]
                                if d == 1
                                else multi[d, live, band, int(x) + int(y), kind]
                            )[0]
                            key = side, x, y
                            table[key] = table.get(key, 0) + val
                prices[edge] = table
            upper = []
            for b in range(8):
                active = {i for k, i in allowed if k == b}
                if not active:
                    continue
                edge = 153 if full or b >= 2 else 152
                fees = budget_options(range(8) if full else [b])
                table = prices[edge]
                pos = {i for i, _, _ in table}
                coats = []
                for f in (0, 1):
                    if not f and not {3, 4} <= A:
                        continue
                    windows = occupied | set(range(4, 12)) if f else occupied
                    moves = {22} if not f else {22, 23}
                    if f and any(r % 8 in A for r in range(55, 60)):
                        moves.add(24 if b >= 3 and not full else -1)
                    for arm in moves:
                        signs = windows | {arm}
                        for i in active:
                            hits = signs | {
                                (48 * ((16768 + 11 * i + v) % 256) % 1024) // 16
                                for v in range(11)
                            }
                            cost = 0
                            for s in pos:
                                a = {s, s ^ 32}
                                q = options(list((a - hits) & fees.keys()))
                                cost += min(
                                    table[s, s in hits | m, (s ^ 32) in hits | m]
                                    + sum(fees[j] for j in m)
                                    for m in q
                                )
                            cases += 1
                            coats.append(cost)
                upper.append(max(coats))
            if upper:
                v = min(upper) if full else max(upper)
                key = (full, d, len(A))
                all_cost[key] = max(v, all_cost.get(key, 0))
                worst = max(worst, v)
    print("physical column choices", cases)
    print("all cases", sorted(all_cost.items()))
    assert worst == 144649612217
    assert max(v for k, v in all_cost.items() if k[0]) == 140724562666
    assert price.additive(0) == 4853
    assert (
        ceil(14246000 * (F(772, 10**9) ** 2 + F(45476, 10**6) ** 2 / (425 * 23273)))
        == 1
    )
    fee = worst + 4854
    err = ceil(
        F(5000000001, 5000000000) * (fee + 62000000000)
        + F(217, 10**12) * (512 + 62) * 10**9
    )
    v = (
        F(1000, 199)
        * (512 * 10**9 - F(15037, 25000) * (71750000000 - F(err, 8)))
        / (512 * 10**9 - F(3, 5) * 509958579976)
    )
    print("final", fee, err, ceil(v * 10**9))
    assert ceil(v * 10**9) == 11814468762


if __name__ == "__main__":
    check()
