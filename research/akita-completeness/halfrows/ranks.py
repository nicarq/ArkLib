"""Check every possible observation dimension, with separate controls for the full-image test."""
from collections import Counter
from math import comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"foldlaw"))
from coverage import BLOCKS, Piece, entropy, groups, list_bits, possible, window


def layout(block):
    by_row = {}
    for i in range(1024):
        parts = [(16768+11*i+s, s) for s in range(11)]
        touched = [(x,s) for x,s in parts if 48*(x%256) < 1024*(block+1)
                   and 48*(x%256)+48 > 1024*block]
        if not touched:
            continue
        row, = {x//256 for x,_ in touched}
        visible = [s for x,s in touched if 48*(x%256)//1024 == block]
        for r in (8,9,10,11):
            if len(visible) >= r:
                assert set(range(r)) <= set(visible) or set(range(11-r,11)) <= set(visible)
                assert (8*r)//11 >= 4
        piece = Piece(len(touched),len(visible))
        if piece.readable >= 10:
            assert groups(piece.slots) == 8
        by_row.setdefault(row,[]).append(piece)
    ordered = tuple(sorted(tuple(sorted(v)) for v in by_row.values()))
    assert ordered == window(block)
    return ordered


def saving(pool,h,r):
    anchor = {p.loss() for p in pool if p.readable == h}
    assert len(anchor) == 1 and h in (10,11)
    return sum(p.loss() for p in pool if p.readable >= r) - max(anchor)


def check(rows,k):
    counts = Counter()
    missed_full = missed_old_pair = 0
    margins = []
    for h in range(1,12):
        m,top,extra,loss,_ = possible(rows,h)
        pool = [p for row in rows for p in row if p.readable <= h]
        assert m <= 44 and top <= 190464
        assert all(p.loss() == 256*min(32*groups(p.slots), 3*(11*groups(p.slots)-8*p.readable))
                   for p in pool)
        saves = {r:saving(pool,h,r) for r in (8,9)} if h in (10,11) else {}
        for d in range(top+1):
            one = (entropy(h)-1)//2
            all_rows = (32*d-loss-1)//m
            offers = {"one":one, "all":all_rows}
            for r,gain in saves.items():
                offers[r] = min((2*entropy(r)-1)//3,(32*d-loss+gain-1)//m)
            target = list_bits(d//k)+130
            winner = next((key for key,capacity in offers.items() if capacity >= target),None)
            assert winner is not None, (h,d,offers,target)
            counts[winner] += 1
            best = max(offers.values())
            margins.append(best-target)
            missed_full += best < list_bits((d+extra)//k)+130
            missed_old_pair += max(v for key,v in offers.items() if key!=9) < target
    assert missed_full and missed_old_pair
    print("unshifted", k, "ranks", sum(counts.values()), "one/all/pair8/pair9",
          *(counts[key] for key in ("one","all",8,9)), "minimum bit slack", min(margins))
    print("unresolved controls with shifted list", missed_full, "without pair9", missed_old_pair)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert 2*190464*99 < 2**32-99
    for b in BLOCKS:
        rows = layout(b)
        k = 7 if b in (0,3) else 8
        assert rows == window(0 if k == 7 else 1)
        edge = sum(p.readable == 0 for row in rows for p in row)
        assert 10-max(0,2*edge-1) > 10-k
    for v in range(1,190464//7+1):
        assert list_bits(v) == 4*(v+127)+comb(v+126,127).bit_length()+4
    check(window(0),7)
    check(window(1),8)
