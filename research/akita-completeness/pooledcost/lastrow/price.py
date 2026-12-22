from fractions import Fraction as F
from math import ceil
from pathlib import Path
import sys
import json

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "coupled"))
import quote
from curves import BANDS, COPIES, Q, S, layouts
from transfer import DEBIT, GAP, SELECT, t1_densities
from sparse_profile import overflow

QUOTIENT = (141, 142, 143, 145, 146, 147, 149, 150)
LIP = 14246000
FLOOR = -62000000000


def prices(path):
    guides, p = quote.tariffs(path)
    assert -8 * sum((v[0] - 1) * n * m for v, n, m in zip(p, BANDS, COPIES)) >= FLOOR
    c = json.loads(path.read_text())[0]
    g = c[:2]
    for y in c[2:]:
        g.append(max(y, 2 * g[-1] - g[-2]))
    slope = F(g[-1] - g[-2], 50)
    assert slope * (F(2**32, Q) ** 4 + F(9, 2 * Q**2)) <= LIP
    print("largest basic slope, rounded common slope", slope, LIP)
    one = {
        tuple(k): tuple(v)
        for k, v in json.loads((HERE.parent / "narrow/rates.json").read_text())
    }
    multi = quote.charges(guides, p)
    assert len(one) == len(multi) == 224
    return one, multi


def choices(a):
    out = []
    for b in range(8):
        possible = set()
        for i in range(128 * b, 128 * (b + 1)):
            rows = {(16768 + 11 * i + u) // 256 for u in range(11)}
            if {r % 8 for r in rows if r < 109} <= set(a):
                possible.add(i % 64)
        out.append(sorted(possible))
    return out


def group_prices(one, multi, full, a):
    residues = {j % 4 for j in a}
    d = len(residues)
    m = 8 if len(a) == 1 else 4
    amt = [[0] * 32 for _ in range(4)]
    for j in range(512):
        band = 0 if j < 80 else 1 if j < 240 else 2 if j < 272 else 3
        p = 171 * (j - 2) % 512
        w = (p + 64) // 128 % 4 in residues
        e = p // 32 % m == a[0] % m
        x = 171 * j % 512 // 16
        for z in range(4):
            n = (z & 1) + (z >> 1)
            kind = -1 if z & 1 else 1 if full else 2 if x == 8 else 0
            rate = (
                one[len(a), w, e, band, n, kind]
                if d == 1
                else multi[d, w, band, n, kind]
            )
            assert rate[0] >= rate[1]
            amt[z][x] += rate[0]
    return amt


def sparse(one, multi):
    worst = {}
    for mask in range(1, 256):
        a = tuple(i for i in range(8) if mask >> i & 1)
        d = len({j % 4 for j in a})
        if d > 2:
            continue
        extra = {5} if 3 not in a or 4 not in a else set()
        windows = {(28 + 8 * r + v) % 64 for r in set(a) | extra for v in range(8)}
        possible = choices(a)
        for full in (True, False):
            if full and not all(possible):
                continue
            amt = group_prices(one, multi, full, a)
            sums = []
            for b, candidates in enumerate(possible):
                if not candidates:
                    continue
                f = 153 if full or b >= 2 else 152
                edge = {3 * c % 64 for c in range(f, f + 32)}
                early = [x if x in edge else x + 32 for x in range(32)]
                assert set(early) == edge
                used = range(8) if full else [b]
                prem = windows | {3 * QUOTIENT[q] % 64 for q in used}

                def value(i):
                    marked = prem | {(33 * i + 3 * u) % 64 for u in range(11)}
                    return sum(
                        amt[int(g in marked) + 2 * int((g ^ 32) in marked)][x]
                        for x, g in enumerate(early)
                    )

                sums.append(max((value(i), i, b, f) for i in candidates))
            pick = (min if full else max)(sums)
            key = full, d, len(a)
            worst[key] = max(worst.get(key, ()), (pick[0], a, *pick[1:]))
    print("all slices, residues mod 4 and 8, cost, A, row mod 64, slice, edge")
    for key, v in sorted(worst.items()):
        print(*key, *v)
    return {
        flag: max(v[0] for k, v in worst.items() if k[0] == flag)
        for flag in (True, False)
    }


def additive(n):
    def fee(a, b):
        return a * a / 16 + b * b / (16 * 425 * (425**2 - 157352))

    e = 176 * fee(F(1734790, 10**9), F(16629482, 10**6))
    e += 1024 * fee(F(193, 10**9), F(11369, 10**6))
    e += n * fee(F(676, 1000), F(6591))
    print(
        "quotient channels, total energy error in millionths, price error",
        n,
        ceil(10**6 * e),
        ceil(LIP * e),
    )
    return ceil(LIP * e)


def finish(worst, large):
    high = max(overflow(d) for d in range(1, 5))
    assert high <= F(55, 10**15)
    raw = F(3, 2**128) + F(218, 2**289) + F(1, 2**244) + F(8, 2**199) + F(55, 10**15)
    eta = SELECT * raw + F(204, 10**12) + t1_densities()
    assert eta <= F(216, 10**12)
    eta = F(216, 10**12)
    cap = max(
        large + additive(0), worst[False] + additive(16), worst[True] + additive(128)
    )
    k = F(S - FLOOR, 8)
    for ratio in [SELECT, F(5000000001, 5000000000)]:
        budget = ceil(ratio * (cap - FLOOR) + (S - FLOOR) * eta)
        value = F(1000, 199) / GAP * (S - DEBIT * (k - F(budget, 8)))
        print(
            "ratio, fee, integrated error, response in billionths",
            ratio,
            cap,
            budget,
            ceil(10**9 * value),
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    one, multi = prices(Path(sys.argv[1]))
    large = max(
        sum(n * multi[k][0] for k, n in cells.items())
        for (_, d, _, _, _), cells in layouts()
        if d >= 3
    )
    print("at least three residues", large)
    assert large == 99403674103
    worst = sparse(one, multi)
    assert worst == {True: 140955543606, False: 145587260024}
    finish(worst, large)
