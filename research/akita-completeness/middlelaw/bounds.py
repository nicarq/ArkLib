"""Exact comparison and geometry budgets for one draw and the reached measure."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
Q = 2**32 - 99


def schedule():
    data = json.loads((ROOT/"witness/input/fp32_dense.aks").read_text())
    plan, = [a["schedule"] for a in data["rows"] if a["schedule"]["root"]["input_witness_len"] == 2**30]
    signature = []
    for stage in [plan["root"]] + plan["recursive_folds"][:2]:
        group, = stage["params"]["groups"]["entries"]
        matrix = group["profile"]["inner"]["matrix"]
        opening = group["opening"]
        signature.append((matrix["input_width"], matrix["output_rank"],
                          group["profile"]["blocks"]["live_blocks"], opening["log_basis_open"],
                          opening["num_digits_open"], opening["num_digits_fold"]))
    assert signature == [(2560, 1, 1024, 3, 11, 6), (256, 1, 110, 4, 8, 3), (1024, 10, 30, 4, 8, 3)]
    assert (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")[5] == "73231"
    return 2560*6 + 1024*11*256//2048, 256*3*16 + 110*8*512//128


def geometry():
    start, base = schedule()
    assert (start, base) == (16768, 15808)
    for b in range(23, 29):
        rows = sorted({(i-base)//128 for i in range(1024*b, 1024*(b+1))})
        assert rows == list(range(8*b-124, 8*b-115))
        sections = [[divmod(256*r+k-start, 11) for k in range(256)] for r in rows]
        touched = {j for section in sections for j, _ in section if j >= 0}
        assert len(touched) <= (82 if b == 23 else 211)
        assert max(touched) < 1024 and max(rows) < 109
        assert all(len({l for _, l in col}) == 9 for col in zip(*sections))
        if b == 23:
            assert sum(j < 0 for sec in sections for j, _ in sec) == 5*256+128
        widths = [len({j for j, _ in section}) for section in sections if min(section)[0] >= 0]
        assert max(widths) <= 25
        assert len(widths) == (3 if b == 23 else 9)
        crossing = sum(1 for j in touched if sum(any(i == j for i, _ in row)
                                                  for row in sections) > 1)
        assert crossing <= 8
        print("block", b, "observed", len(touched), "row widths", widths, "split", crossing)


def completion():
    assert Q**(422*1024) > (1 << (32768*422-1))
    for deficiency in range(6):
        for size in (24, 25):
            assert 16*(2*size-deficiency) - 33*size + 3*(256-211-1-8) >= 3
    for deficiency in range(20):
        for size in (24, 25):
            dim = (164-deficiency)//2 + 64
            assert 16*(2*size-deficiency) - 33*size + 3*(256-dim-8) >= 7
    caps = []
    for j in range(10):
        r = min(422, (64+3*(249*j+(9-j)*(211+j)))//16)
        for t in range(max(1, 2*j), 19):
            for d in range(max((t+1)//2, t-2), min(16, t)+1):
                caps.append(((r+t+128-8*d)//2, r, t, d, j))
    assert max(caps)[0] == 246
    print("largest support cap and r,t,d,j", max(caps))
    print("maximum certified observation deficits, block 23 / blocks 24-28:", 19, 5)


def repetitions():
    possible = []
    for h in range(1, 10):
        for q in range(1, h):
            for g in range(1, 212):
                size = 255-g-27
                possible.append(h*size - h*(h-1) - q*(211-g+8))
    assert min(possible) > 0
    print("least excess of variable occurrences over the pivot allowance", min(possible))
    def required(width):
        counts = Counter(i % 11 for i in range(width))
        return min(sum(counts[v] for v in missing) for missing in combinations(range(11), 3))
    assert (required(128), required(64)) == (33, 16)
    least = min(3*(192-p) + max(0, 97-p) - 11*(82-g) - 4*8
                for g in range(1, 83) for p in range(49, g+8))
    assert least == 5
    print("mixed window, two crowding costs", required(128), required(64), "slack", least)


def union_cost():
    chosen = 6*11*2*9
    single = 60*2*211*11
    minors = 6*11*2
    comparisons = Fraction(chosen, 2**2047) + Fraction(single + minors*211*11*9, 2**4095)
    reached = Fraction(251, 250)*comparisons
    assert reached < Fraction(1, 2**2036)
    assert reached + Fraction(1, 2**3600) < Fraction(1, 2**2035)
    assert reached + Fraction(1, 2**161) < Fraction(1, 2**160)
    print("paid completion trials", chosen, "one-slot trials", single, "minor trials", minors)
    print("uncovered mass on certified windows < 2^-2036 on the earlier good event")
    print("with earlier comparison exceptions < 2^-2035, including weighted bias < 2^-160")


if __name__ == "__main__":
    geometry()
    completion()
    repetitions()
    union_cost()
