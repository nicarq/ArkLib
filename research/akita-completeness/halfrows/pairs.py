"""Four T2 images from each nine-row T1 window, with no minimum input rank."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/"foldlaw"),str(ROOT/"shifts")]
from coverage import list_bits
from window_rows import pieces


def layout():
    for b in range(23,29):
        window = range(8*b-124,8*b-115)
        assert list(window) == sorted({(x-15808)//128 for x in range(1024*b,1024*(b+1))})
        images = Counter()
        for row in window:
            p = pieces(row)
            images.update(p)
            assert len(p)<=25
            assert sum(min(32,3*n) for n in p.values())<=747
        assert len(images) <= 211
        missing = sum(11-n for n in images.values())
        assert min(images.values())>=1 and max(images.values())<=11 and 3*missing<=51
        inner = list(window)[1:-1]
        largest = max(len(pieces(i) | pieces(j)) for i,j in combinations(inner,2))
        assert largest<=50
        print("block",b,"observed",len(images),"missing slots",missing,"pair width",largest)


def minimum_prefix(r,n,j):
    if n==j:
        return 0 if 16*r<=64+747*j else 423
    return max(0, -((64+747*j-16*r)//(3*(n-j)))-j)


def check():
    counts = Counter()
    hard = Counter()
    worst = 10**9
    for n,p in ((9,2),(4,1),(2,0)):
        for d in range(17):
            for t in range(d,min(d+2,2*d,2*n)+1):
                delta = t-d
                e = max(1,d,p+delta)
                assert e<=16
                for j in range(max(delta,t-n),t//2+1):
                    for r in range(423):
                        a = minimum_prefix(r,n,j)
                        b = minimum_prefix(r,n,t-j)
                        for k,lo in ((j,a),(t-j,b)):
                            def allowed(c):
                                return 16*r <= 64+3*(249*k+(n-k)*(c+k))
                            assert lo==423 or allowed(lo)
                            assert lo==0 or not allowed(lo-1)
                        if a+b>r:
                            continue
                        if d and r+t<56*d:
                            counts["whole"]+=r-a-b+1
                            continue
                        for c in range(a+b,r+1):
                            if r-c<24*e:
                                counts["high"]+=1
                            elif r-c<32*e and c+t<32*d:
                                counts["mixed"]+=1
                            else:
                                assert n==9 and r-c<24*(3+delta)
                                right = 16*r-51
                                poor = 2*747+7*3*50
                                rich = 3*747+6*3*(c-a+1)
                                gap = right-max(poor,rich)
                                assert gap>=1, (n,d,t,j,r,c,gap)
                                worst = min(gap,worst)
                                hard[d,t,j]+=1
                                counts["pair"]+=1
    assert min(counts.values())>0 and len(counts)==4
    print("feasible tuples by route",dict(counts))
    print("pair route by (d,t,smaller increment)",dict(hard),"minimum gap",worst)
    assert 2*422*1024*99 < 2**32-99
    assert 6*2*423*2*(12**7+7) < 2**40
    spare = min(32768*e-1-list_bits(1024*(8*e-1)) for e in range(1,17))
    assert spare>2000
    print("minimum list slack in bits",spare)
    assert 6*(10+16*6*21)*2**1900 < 2**spare


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    layout()
    check()
