from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"fifteen"))
from controls import strip, b_support, d_support, t_support
from bounds import Q, TRANSFER, list_risk, tail


def band(a, r):
    return tuple(j+8*r for j in sorted(strip(a)))


def allowed(r, full):
    H = set().union(*(band(a, r) for a in range(10)))
    if not full:
        H -= set(range(32))
    safe = {k for k in range(2560) if H.isdisjoint({k} | t_support(k))}
    anchors = {k for k in safe if 6*k//256 == (6*k+5)//256 == r}
    return safe, anchors


@cache
def loss(n, bits, products, first=False):
    c = 511*products+255*first
    return list_risk(1, 0, c, 256*n, 256*bits+8192*first)


def profile(rows, addresses, shared):
    assert len(rows) == 2 and min(addresses) >= 32
    counts = Counter()
    seen = set()
    for i in rows:
        for u in range(88):
            if 11*(i%128)+u//8 in addresses:
                seen.add(i//128)
                counts[(0 if shared else i, u//11)] += 1
    fee = sum(min(32, 3*j) for j in counts.values())
    products = len(seen)+int(any(d_support(i).intersection(addresses) for i in rows))
    return len(addresses), fee, products


def exceptional(r, a, rows):
    H = band(a, r)
    J = H if min(H) >= 32 else H[5:]
    same = rows[0]%128 == rows[1]%128
    n, d, c = profile(rows, J, same)
    if len(J) == 3:
        assert J == (33, 34, 35) and not same and (d, c) == (70, 1)
        route = "short"
    elif same:
        assert c == 2 and d <= 214
        assert min(J)//11 == max(J)//11 == rows[0]%128
        route = "shared"
    else:
        assert c <= 3 and d <= 192
        route = "split"
    return route, (n, d, c)


def pairs(r):
    counts = Counter()
    shapes = Counter()
    hard = set()
    for a in range(10):
        H = tuple(j for j in band(a, r) if j >= 32)
        residues = {j//11 for j in H}
        assert len(residues) in (1, 2)
        covered = 0
        for remainder in residues:
            for b in range(8):
                i = remainder+128*b
                assert b_support(i).intersection(H) == {j for j in H if j//11 == remainder}
        for rows in combinations(sorted(b*128+k for k in residues for b in range(8)), 2):
            if not set(H) <= set.union(*(b_support(i) for i in rows)):
                continue
            covered += 1
            route, shape = exceptional(r, a, rows)
            counts[route] += 1
            shapes[shape] += 1
            if route == "shared":
                hard.add(rows)
        if len(residues) == 1:
            k, = residues
            for b in range(8):
                i = 128*b+k
                for j in range(1024):
                    if j%128 == k:
                        continue
                    rows = tuple(sorted((i, j)))
                    covered += 1
                    route, shape = exceptional(r, a, rows)
                    assert route == "split"
                    counts[route] += 1
                    shapes[shape] += 1
            assert covered == comb(1024, 2)-comb(1016, 2)
        else:
            assert covered == 64
        free = comb(1024, 2)-covered
        counts["untouched"] += free
        shapes[(1, 0, 1)] += free
    assert sum(counts.values()) == sum(shapes.values()) == 10*comb(1024, 2)
    assert len(hard) == counts["shared"] == (112, 112, 84, 112)[r]
    for (n, d, c), count in shapes.items():
        assert count > 0 and loss(n, d, c) < F(1, 2**515)
    safe, anchors = allowed(r, False)
    print("T1", r, "columns", len(safe), "anchors", len(anchors),
          "free/split/short/shared", *(counts[s] for s in ("untouched", "split", "short", "shared")))
    return hard


def check():
    assert Q == 2**32-99
    for n, d, c in ((1, 0, 1), (3, 70, 1), (8, 192, 3), (8, 214, 2)):
        assert loss(n, d, c) < F(1, 2**515)
    fees = [sum(min(32, 6*v) for v in Counter(x//11 for x in range(j, j+64)).values())
            for j in range(11)]
    assert max(fees) == 214 and fees[6] > 210
    print("two reads across 64 consecutive pieces, bits per 256-word lane", *fees)
    H = band(2, 0)
    sample = (14, 142)
    assert H == tuple(range(156, 164))
    assert profile(sample, H, True) == (8, 210, 2)
    assert profile(sample, H, False) == (8, 374, 2)
    assert loss(8, 374, 2) > 1 and loss(8, 210, 2) < F(1, 2**1550)
    print("14 and 142 with unequal scalar rows, blocked row only below 2^-1550")
    hard = [pairs(r) for r in range(4)]
    assert sample in hard[0] and all(sample not in h for h in hard[1:])
    print("unordered root pairs per early image", comb(1024, 2))
    print("all pairs and output rows across four early images", 40*comb(1024, 2))
    all_anchors = set()
    for r in range(4):
        safe, anchors = allowed(r, True)
        separated = {k for k in anchors if k not in t_support(k)}
        print("arbitrary row count, T1", r, "columns", len(safe), "anchors", len(anchors),
              "separated single columns", len(separated))
        assert anchors-separated == {51*r}
        all_anchors.update(separated)
    assert len(all_anchors) == 117
    assert loss(8, 0, 9, True) < F(1, 2**16462)
    print("one column, any nonempty row support", len(all_anchors))
    exception = F(1, 2**128)+10*F(1, 2**515)
    assert TRANSFER*exception < F(1, 2**127)
    energy = tail(10, 427000, 207, 95)
    assert TRANSFER*(exception+energy) < F(1, 2**94)
    assert F(1, 2**90)+TRANSFER*(exception+energy) < F(1, 2**89)
    print("rank and activity below 2^-127, ten images above 427000 below 2^-94")
    print("136 designated images above 5958000 below 2^-89")


if __name__ == "__main__":
    check()
