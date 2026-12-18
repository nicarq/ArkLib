from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "freeimage"))
from positions import raw, plans, pair, repair, Q, windows, early_counts

DEFICIT = 42
SOURCES = tuple(range(66, 109))
RANK_COST = 1024*32*DEFICIT


def early():
    for start, targets in ((132, (0, 1)), (18, (2, 3))):
        cols = [start+2*i for i in range(60)]
        assert all(set(cols) <= repair(a) for a in targets)
        for r, col in enumerate(cols):
            last = 256*r + col
            assert last%6 == 0 and col <= 250
            assert all((256*x+j)//6 < last//6
                       for x in range(r+1) for j in cols[:r+1] if (x, j) != (r, col))
    assert set(range(132, 251, 2)) <= set(range(32, 256))
    assert 51*1024*64 < Q//2 and 2*7**2 < Q
    assert (comb(64,31)*comb(33,10)).bit_length()-1 == 87
    first = F(2*2*60*9**64, 2**256)
    other = F(1, 2**41)+F(2*(4*24*comb(26,2)+6*comb(8,2))*9**64, 2**256)
    assert first < F(1, 2**45) and other < F(1, 2**37)
    _, rows = windows(8)
    assert set(range(38,54)) <= set(rows)
    early_counts()
    print("two minors and tagged rows, powers of two below", -45, -37)
    return max(first, other)


def anchors():
    choices = 0
    for b in range(6, 10):
        counts = []
        for a in range(10):
            positions = range(64*a+4, 64*a+64)
            seen = {j//11 for j in positions}
            assert max(seen) < 59
            candidates = set()
            for i in range(1024):
                if i%128 in seen:
                    continue
                r, j = divmod(16768+11*i, 256)
                good = [k for k in range(j, min(j+11, 256))
                        if all(64*a+3*k+d-64*b in positions for d in (0,1))]
                if r < 109 and len(good) >= 9:
                    assert all(raw(r, k) == i for k in good)
                    candidates.add(i)
            shared = {i%128 for i in candidates if i%128 >= 59}
            assert len(candidates) > DEFICIT and 128-59-len(shared)-DEFICIT >= 8
            counts.append((len(candidates), len(shared)))
            choices += 1
        print("block, minimum candidates and maximum forbidden residues", b,
              min(i for i, _ in counts), max(j for _, j in counts))
    assert choices == 40 and 11*59 >= 640 and 11*128 == 1408
    assert Q**1000 > 2**31999 and 2*99*1024*2048 < 2**32
    rate = F(Q**48, 8**640)
    compression = 2*rate/(1-rate)
    assert compression < F(1, 2**382)

    def size(d):
        return Q**128*16**d+2*Q**64*256**d

    assert 6*size(2558)*2**10000 < Q**1024

    def collision(h):
        return F(size(2813)**2*8**(256*(88-8*h)), Q**2048)

    assert collision(9) < F(1, 2**4100) and collision(8) > 1
    loss = choices*(F(1, 2**129)+F(1, 2**130))
    assert loss < F(1, 2**123)
    print("B0, nine-slot collision, union of mask hits, powers below", -382, -4100, -123)
    return loss + 5*compression + F(1, 2**9999)


def plane_bits(r, cols):
    planes = [(i, (8*u+t)//11, (8*u+t)%11) for j in cols
              for i, u in [divmod(256*r+j-16768,11)] for t in range(8)]
    assert len(set(planes)) == 8*len(cols)
    assert all(0 <= i < 1024 and 0 <= g < 8 for i, g, _ in planes)
    return sum(2 if d == 10 else 3 for _, _, d in planes)


def test_rows(name, row_sets, domain, p, ell, trials, limit=None):
    minimum = min(plane_bits(r, domain) for r in SOURCES)
    s = limit or max(map(len, row_sets))
    for rows in row_sets:
        used = set()
        for r in rows:
            indices = {raw(r, j) for j in domain}
            assert indices.isdisjoint(used)
            used.update(indices)
    w = p+s-ell
    cost = ell*256*(minimum-24*w)
    margin = cost - RANK_COST - (4*trials*comb(s, ell)).bit_length()
    print(name, len(domain), minimum, w, ell, margin)
    assert margin > 7000
    return margin


def late():
    mixed = sum(comb(41,j) for j in range(1,7))
    assert mixed == 5358577
    margins = [test_rows("mixed", [range(68,109)], range(16,256), 0, 1, mixed, 6)]
    combos = set()
    for j in range(512):
        early, late = (tuple(x for b in part for x in pair(b, j)) for part in plans(j))
        assert len(set(early)) == 14 and set(early) <= set(range(60))
        assert all(len({x%3 for x in early[i:i+3]}) == 3 for i in range(12))
        assert len(late) == 10 and set(late) <= set(range(68,109))
        combos.add((early,late))
    margins.append(test_rows("middle", [z for _,z in combos], range(256), 14, 1, len(combos)))
    assert margins[-1] < 1024*32
    margins.append(test_rows("entropy", [SOURCES], range(32,256), 60, 2, 1))
    margins.append(test_rows("invisible", [SOURCES], range(224,256), 0, 32, 1))
    for a in range(4):
        cols = repair(a)
        assert not cols & {64*a+j for j in range(14,53)}
        margins.append(test_rows(f"full-{a}", [SOURCES], cols, 60, 3, 1))
        margins.append(test_rows(f"half-{a}", [SOURCES], cols, 27, 2, 1))
    print("late tests, mixed tuple upper bound, position types", len(margins), mixed, len(combos))
    return F(len(margins), 2**min(margins))


def entropy():
    early = {s+i for s in (0,27) for i in range(11,27)}
    late = {s+i for s in (55,82) for i in range(11,27)}
    assert len(early) == len(late) == 32 and not early & late
    assert early <= set(range(60)) and late <= set(SOURCES)
    assert all(32 <= 8*i+j < 256 for i in range(11,27) for j in range(8))
    assert 28*8 == 224
    for k, extra0, invisible in ((3,511,0),(4,511,0),(4,2558,12)):
        span = (110-invisible)*2048
        margins = [((16*v-1)*2048-extra0-256*k)*31999//1000 - b*length
                   for v, length, b in ((1,span//2+extra0,8),(1,span+extra0,4),(2,span+extra0,8))]
        assert min(margins) > 28000
        print("B1 reductions, A0 and D0 cost, three support margins", k, extra0, *margins)
    extra = 511+255+2047+5*511
    assert extra == 5368

    def full(unpaid):
        return 4*F(Q**128*2**(extra+unpaid*2048)+2*Q**64*4**(extra+unpaid*1024), Q**1024)

    def half(unpaid):
        return 8*F(Q**64*2**(extra+unpaid*2048), Q**768)

    assert full(9) < F(1, 2**1548) and half(8) < F(1, 2**772)
    assert full(10) > 1 and half(9) > 1
    print("binary exponents below, full and half", -1548, -772)
    assert 8*Q**64*2**(extra+2047+9*2048+4869) < Q**1024
    assert 8*Q**64*2**(extra+2047+11*2048+773) < Q**1024
    assert 8*Q**64*2**(extra+2047+12*2048) > Q**1024
    print("CRT-only tail, exact and relaxed early rank, half exponents below", -4869, -773)
    return F(1, 2**28000) + max(full(9), half(8), F(1, 2**4869))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    loss = early() + anchors() + late() + entropy()
    assert F(1009,1000)*loss < F(1, 2**30)
    print("lost mass after selection below 2^-30")
    print("failed controls with deficit 43, eight slots, and a further unpaid T1 row")
    assert (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")[5] == "73231"
