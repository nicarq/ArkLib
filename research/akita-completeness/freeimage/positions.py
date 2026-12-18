from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "rotloss"), str(ROOT / "characters")]
from layout import Q, check_layout, plans, pair
from row_selection import BAD, SITES, layout, choose

AUX = set(range(77, 85))
ANCHORS = {862, 864, 959, 961}
ORDERS = {
    180: (
        0x8000c080009fe0010000030000070fc0, 0x8400000c101ff0000218020030000060,
        0x8000c080009fe0010000030001070000, 0x8400000c101ff0000218020030000060,
        0x8000c080009fe0010000030001070000, 0x8400000c101ff0000218020020000060,
        0x8000c081409fe0010000030001070000, 0xff00000c101ff0028210020020000060,
    ),
    256: (
        0x8800c090109fe0038200230040070fc0, 0x8608808c111ff0030218220030440460,
        0x8800c090109fe0038200230041070400, 0x8608808c111ff0030218220030040460,
        0x8800c090109fe0038200230041070400, 0x8608808c111ff0030218220030040460,
        0x8800c091509fe0038200230041070400, 0xff08808c111ff0028218220030040460,
    ),
}


def sample(size):
    words = ORDERS[size]
    result = {i for i in range(1024) if words[i//128] >> (i%128) & 1}
    assert len(result) == size
    return result


def repair(a):
    return {j for j in range(16, 256) if not 14 <= j-64*a < 53}


def raw(row, j):
    slot = 256*row+j-16768
    return slot//11 if 0 <= slot < 11264 else -1


def hall_margin(candidates, pivots, end):
    margin = min(len(c)-1-pivots+6*(end and i == 0) for i, c in enumerate(candidates))
    lengths = [sorted(len(c | d) for j, d in enumerate(candidates) if j != i)
               for i, c in enumerate(candidates)]
    for s in range(2, len(candidates)+1):
        threshold = sorted(group[s-2] for group in lengths)[s-1]
        margin = min(margin, threshold-s-pivots)
    return margin


def placement(tags, pivots):
    assert ANCHORS <= tags and min(i%128 for i in ANCHORS) >= 59
    assert all(128*b+s in tags for s in AUX for b in range(8))
    assert min(AUX)*11 >= 640 and (max(AUX)+1)*11 <= 1408
    assert max((8*u+k)//88 for u in range(640) for k in range(8)) < 59
    margins = []
    for a in range(4):
        allowed = repair(a) - set(range(128, 195))
        assert not (allowed & set(range(64*a+14, 64*a+53)))
        assert set(range(16, 128)) <= allowed or a != 3
        candidates = [{j for j in allowed if raw(r, j) in tags} for r in range(65, 110)]
        assert all(j >= 195 for j in candidates[0]) and all(j < 128 for j in candidates[-1])
        margins.append(hall_margin(candidates, pivots, a == 3))
    return margins


def low_projection(tags):
    eligible = set(SITES)-BAD
    minimum = min(sum(raw(x, j) in tags for j in range(32, 256)) for x in eligible)
    assert minimum >= 11+6
    for x in eligible:
        hidden = [i for i in tags if i%128 >= 24 and i%128 not in AUX
                  and 32 <= 16768+11*i-256*x <= 245]
        assert hidden
        i = min(hidden)
        assert sum(raw(x, j) == i for j in range(32, 256)) == 11
        assert all(i != raw(y, j) for y in eligible-{x} for j in range(32, 256))
    selections = set()
    for r in range(512):
        table = layout(r)
        for mask in range(1, 16):
            blocks = choose(table, mask, True)
            rows = [table[b][i] for b in blocks for i in range(4) if mask >> i & 1]
            assert 0 < len(rows) == len(set(rows)) <= 6 and set(rows) <= eligible
            selections.add(tuple(sorted(rows)))
    print("mixed selections, distinct tuples, minimum slots", 512*15, len(selections), minimum)


def windows(t):
    start = 1408+128*min(3, 8-t)
    return range(start, start+128*t), range(6*start//256, 6*(start+128*t)//256)


def assignments(k):
    t = max(3, (k+127)//128)
    interval, rows = windows(t)
    order = sorted(interval, key=lambda col: (not 16 <= 6*col%256 <= 250, 6*col%256, col))
    return rows, order[:k]


def early_counts():
    for t in range(3, 9):
        interval, rows = windows(t)
        assert len(rows) == 3*t and 1408 <= min(interval) <= max(interval) < 2559
        assert 6*min(interval) == 256*min(rows) and 6*interval.stop == 256*rows.stop
        first = 180 if t == 3 else 128*(t-1)+1
        needed = len(rows)+2
        usable = [repair(a) for a in range(4)]
        smallest = 256
        head = 256
        for k in range(first, 128*t+1):
            region, columns = assignments(k)
            assert region == rows and len(columns) == k == len(set(columns))
            if k == 1024:
                assert set(columns) == set(range(1408, 2432))
            slots = {r: set() for r in rows}
            for x in columns:
                r, j = divmod(6*x, 256)
                if j+5 < 256:
                    slots[r].add(j)
            for r, pool in slots.items():
                assert len({j%6 for j in pool}) == 1
                smallest = min(smallest, *(len(pool & c) for c in usable))
                if r < rows.start+6:
                    head = min(head, len(pool & set(range(16, 128))))
        assert smallest >= needed and head >= 8
        selected = [i for i in range(10, 27) if 27+i in rows]
        targets = [start+i for start in (27, 55, 82) for i in selected]
        assert len(set(targets)) == 3*len(selected)
        assert all(65 <= x <= 108 for x in targets[len(selected):])
        assert all(80 <= 8*i+j < 216 for i in selected for j in range(8))
        print("tag sizes, modified rows, candidate minima, entropy rows per band",
              first, 128*t, len(rows), smallest, head, len(selected))


def layers():
    groups = {}
    for i in range(1024):
        for u in range(11):
            r, j = divmod(16768+11*i+u, 256)
            assert raw(r, j) == i
            w = int(8*u%11 == 10)
            g, d = divmod(8*u+w, 11)
            assert g < 8 and d < 10 and 8*u+w == 11*g+d
            if j >= 16:
                groups.setdefault((i, g), set()).add(r)
    assert max(map(len, groups.values())) == 1
    print("T0 slots, selected native groups used by two rows", 11264, 0)


def verify():
    check_layout()
    assert Q == 2**32-99 and 7*sum(128**j for j in range(5)) < Q//2
    assert (comb(64, 31)*comb(33, 10)).bit_length()-1 == 87
    assert 51*(1024*7+14) < Q//2 and 2*(6*64*16)**2 < Q
    assert all({j%6 for j in repair(a)} == set(range(6)) for a in range(4))
    for r in range(512):
        early, _ = plans(r)
        seq = [x%3 for b in early for x in pair(b, r)]
        assert all(len(set(seq[i:i+3])) == 3 for i in range(12))
    assert sample(180) < sample(256)
    for k, p in ((180, 12), (256, 27)):
        margins = placement(sample(k), p)
        assert min(margins) >= 0
        print("seed size, maximum early pivots, Hall margins", k, p, margins)
    assert min(placement(sample(180), 13)) < 0
    concentrated = set(range(180)) | ANCHORS | {128*b+s for b in range(8) for s in AUX}
    assert min(placement(concentrated, 12)) < 0
    print("failed controls, extra pivot and concentrated rows")
    low_projection(sample(180))
    layers()
    early_counts()
    print("tag counts, distinct attained ranks, proof bytes", 1024-180+1, 1024-181+1, 73231)
    assert (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")[5] == "73231"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    verify()
