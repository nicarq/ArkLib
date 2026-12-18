from collections import Counter
from itertools import product
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "reference"))
from model import schedule

Q = 2**32 - 99
ROWS = range(512)
EARLY = 7
LATE = 5


def plans(r):
    b = 16 if r < 448 else 15
    return range(b,b+EARLY), range(24,24+LATE)


def pair(b,r):
    return tuple((1024*b+r+512*i-15808)//128 for i in (0,1))


def check_layout():
    assert schedule() == [(8,6),(16,3),(16,3),(32,2)]
    config = json.loads((ROOT/"witness/input/fp32_dense.aks").read_text())
    s, = [item["schedule"] for item in config["rows"]
          if item["schedule"]["root"]["input_witness_len"] == 2**30]
    for level,twos in zip([s["root"], *s["recursive_folds"][:2]], [10,0,0], strict=True):
        op = level["params"]["groups"]["entries"][0]["opening"]
        assert op["fold_challenge_config"] == {"count_pm1":31,"count_pm2":twos}
    assert divmod(6*1408,256) == (33,0)
    ways = set()
    for r in ROWS:
        early,late = plans(r)
        a = [x for b in early for x in pair(b,r)]
        z = [x for b in late for x in pair(b,r)]
        assert a == [a[0]+4*j for j in range(14)]
        assert 0 <= a[0] and a[-1] < 60
        assert 68 <= z[0] and z[-1] <= 108 and len(set(x%11 for x in z)) == 10
        assert all(x%3 != y%3 for x,y in map(lambda b: pair(b,r),early))
        assert max(Counter(x%3 for x in a[i::2]).most_common(1)[0][1] for i in (0,1)) == 3
        for i in range(2):
            offsets = {(1024*b+r+512*i-15808)%128 for b in early}
            assert len(offsets)==1
        pivots = {(16768-256*x)%11 for x in z}
        free, = set(range(11))-pivots
        cols = [j for j in range(6,256) if j%11 == free]
        assert {j%6 for j in cols} == set(range(6))
        assert all((256*x+j-16768)%11 != 0 for x,j in product(z,cols))
        assert len({(256*x+j-16768)//11 for x,j in product(z,cols)})>=10
        assert all(0 <= (256*x+j-16768)//11 < 1024
                   for x,j in product(z,range(6,256)))
        ways.add((a[0],z[0],free))
    print("column pairs, distinct early/late placements",len(ROWS),len(ways))
    print("early multiplicity by cell at seven blocks",3)
    print("ten separate late residues with six free early pivot types")


def check_rank_counts():
    assert len({(256*4*k)%30 for k in range(15)}) == 15
    for p in (1,2,4,8):
        assert {256*4*k%(11*p) for k in range(11)} == set(range(0,11*p,p))
        assert 30+11*p < 256
    for start in range(5):
        slots = {(6*j+i)%30 for j in (start,start+1) for i in range(6)}
        for parity in range(2):
            assert len(slots & set(range(parity,30,2))) == 6
    assert 2*(6*64*16)**2 < Q
    assert (8**2-1)%3 == (1+8**2+8**4)%3 == 0
    assert (31+10)==41 and 1024*2*2 < Q//2
    pieces = 2*((Q+7)//8+2)+(2*Q+7)//8+4
    assert 512*2*10*pieces**256*2**240 < Q**256
    assert (1 << 199)+1 < (1 << 200)
    print("rank loss before first-passing transfer below 2^-40")
    print("one extra late row repeats a pivot residue", [4*i%11 for i in range(12)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_layout()
    check_rank_counts()
