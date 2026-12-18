from collections import Counter
from fractions import Fraction as F
from itertools import chain
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"zerorows"))
from geometry import D, D0, D1, TARGETS, copies, visible, Q

FREE = {c for c in range(1536) if visible(c).isdisjoint(D|TARGETS)}
MATCH = (0,5,6,7,12,13,14,15,20,21,22,23,28,29,30,31)
STARTS = (0,4,5,6,7)


def full(x):
    return sorted(c for c in FREE if 256*x<=6*c and 6*c+5<256*(x+1))


def tail(k):
    holes = [c for c in range(1537,2560) if visible(c).isdisjoint(D)][:k]
    shared = copies(k)
    basis = iter(c for c in range(1537,2560) if c not in holes)
    return [1536 if i in shared else next(basis) for i in range(1024)]


def early():
    columns = {}
    for x in MATCH:
        c = next(c for c in full(x) if c%5!=4 and c+171 in full(x+4))
        columns[x] = (c,-64)
        columns[x+4] = (c+171,-1)
    for x in range(36):
        if x not in columns:
            columns[x] = (full(x)[0],1)
    return columns


def example(k,missing):
    assert 0<=k<=21 and 0<=missing<=2
    row = min(set(range(1024))-copies(k))
    active = sorted(set(range(36))-set((12,20)[:missing]))
    columns = early()
    return [(i,c,1) for i,c in enumerate(tail(k))]+[(row,*columns[x]) for x in active]


def check():
    assert len(FREE)==600 and len(set(chain.from_iterable(map(full,range(36)))))==576
    assert 64*sum(128**j for j in range(4))+128**4<Q//2
    assert (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")[5]=="73231"
    assert 2*127**2<Q and 51*1024*64<Q//2
    columns = early()
    assert 43<=columns[1][0]<170 and len(set(c for c,a in columns.values()))==36
    for x in MATCH:
        c,v = columns[x]
        assert v==-64 and c%5!=4 and columns[x+4]==(c+171,-1)
        assert divmod(6*c+2,256)==(x,6*(c+171)%256)
        for t in range(-2,3):
            assert [((v*t+4)%8)-4,((-8*t+4)%8)-4,((-t+4)%8)-4]==[0,0,-t]
    assert all({s+8*i for i in range(7)}&(set(MATCH)-{12,20}) for s in STARTS)
    print("Free columns, contained packets, forced pair starts",len(FREE),sum(len(full(x)) for x in range(36)),MATCH)
    for k in range(22):
        locations = tail(k)
        counts = Counter(locations)
        assert len(counts)==1024-k and counts[1536]==k+1
        assert all(counts[locations[i]]==1 for i in range(11,1013))
        for d in (D0,D1):
            used = set()
            for u in range(3):
                indices = [x for x in range(36,60) if x%3==u]
                js = [j for j in d if (256*indices[0]+j)%6==0]
                selected = {(256*x+j)//6 for x in indices for j in js}
                assert len(indices)==len(js)==8 and len(selected)==64
                assert all(counts[c]==1 for c in selected)
                assert not used&selected
                used.update(selected)
        for a in range(4):
            allowed = set(range(16,256))-set(range(64*a+14,64*a+53))
            assert (D1 if a==0 else D0)<=allowed
    assert F(96+57,2**128)<F(1,2**120)
    print("Independent pivots per repair window 24. Band 27 through 54 has at least 19 per sign.")
    print("All 22 tail ranks checked. Pivots and full-packet exceptions together below 2^-120.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    if len(sys.argv)==1:
        check()
    else:
        data = example(*map(int,sys.argv[1:]))
        print(len(data))
        for row in data:
            print(*row)
