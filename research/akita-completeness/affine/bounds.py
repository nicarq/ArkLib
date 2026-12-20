from fractions import Fraction
from itertools import product
from math import comb
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
Q = 2**32 - 99
N = 1024


def collisions(k):
    return sum((-1)**i * comb(2*k, i) * comb(17*k-16*i-1, 2*k-1)
               for i in range(15*k//16+1))


def layout():
    catalog = json.loads((ROOT/"witness/input/fp32_dense.aks").read_text())
    plan, = [entry["schedule"] for entry in catalog["rows"]
             if entry["schedule"]["root"]["input_witness_len"] == 2**30]
    stages = [plan["root"]] + plan["recursive_folds"][:2]
    root, first, second = [stage["params"]["groups"]["entries"][0] for stage in stages]
    assert [g["opening"]["num_digits_fold"] for g in (root, first, second)] == [6, 3, 3]
    assert (first["opening"]["log_basis_open"], first["opening"]["num_digits_open"]) == (4, 8)
    assert [g["profile"]["blocks"]["live_blocks"] for g in (root, first, second)] == [1024, 110, 30]
    assert [g["profile"]["inner"]["matrix"]["input_width"]
            for g in (root, first, second)] == [2560, 256, 1024]
    assert second["profile"]["inner"]["matrix"]["output_rank"] == 10
    start = 256*2048*3 + 110*512*8
    block = 1024*128
    assert start == 15808*128
    assert (16*block-start)//8 == 9216
    tail = start + 110*2048*8 - 29*block
    assert tail == 192*128
    assert tail+8*(512+2048+5*256) == 432*128
    for b in range(23, 29):
        begin = (b*block-start)//8
        assert divmod(begin, 2048) == (8*b-124, 1024)
        assert divmod(begin+block//8, 2048) == (8*b-116, 1024)
    print("base-16 words in the three pools", block//8, (16*block-start)//8, 2048+5*256)


def price():
    for k, bits in [(8, 44), (16, 48)]:
        assert (collisions(k)**8 << bits) < Q**(2*k)
        print("digit moment", 2*k, "pairs", collisions(k), "saved bits", bits)
    assert 2*(16*32)**2 < Q and 15*16 < Q
    sparse = sum(comb(128, i)*(Q-1)**i for i in range(1, 13))
    assert sparse < 2**450
    assert Q*collisions(8)**8 * 2**12 < Q**16
    fee = Fraction()
    for name, positions, words, removed, surplus in (
            ("T1", 60, 16384, 0, 1024), ("block 15", 10, 9216, 0, 1024),
            ("block 29", 10, 3328, 6, 768)):
        threshold = 4*surplus - 8*256
        cost = 2*positions*2**450 * Fraction(17, 16)**(words//2) / 2**threshold
        exponent = (cost.denominator//cost.numerator).bit_length()-1
        assert cost < Fraction(1, 2**exponent) and exponent >= 400
        fee += cost
        print(name, "whole-pool rank suffices", (words-removed+surplus)//2,
              "surplus", surplus, "threshold bits", threshold, "loss below 2^-"+str(exponent))
    margins = [48*(N+r)-32*(2*r+2+N-r)-8192-450 for r in range(N)]
    assert min(margins) == 7678
    endpoints = 60*sum(Fraction(1, 2**m) for m in margins)
    assert endpoints < Fraction(1, 2**7660)
    print("short endpoint records, smallest margin", min(margins), "union below 2^-7660")
    reached = Fraction(251, 250) * (fee+endpoints+Fraction(1, 2**162))
    assert reached + Fraction(1, 2**160) < Fraction(1, 2**159)
    print("all new losses plus inherited 2^-160 below 2^-159")


def ranks():
    cases = set()
    for f, g, u, v in product(range(8), range(8), range(3), range(3)):
        t = f+g+u+v
        lower = f+g+max(u, v)
        if t and max(u, v) < 2 and (u, v) != (1, 1) and lower <= 8:
            cases.add((t, f, g, u, v))
    assert max(cases)[0] == 8
    assert (8, 4, 4, 0, 0) in cases
    print("surviving positive rank tuples before other tests", len(cases),
          "maximum whole increment", max(cases)[0])


if __name__ == "__main__":
    layout()
    price()
    ranks()
