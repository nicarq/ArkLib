from collections import Counter
from itertools import product
from pathlib import Path
from math import comb

import count


def placement():
    targets = sorted((256*r+s+2*r)//6 for s in (18,132) for r in range(60))
    assert targets == [43*r+h for r in range(60) for h in (3,22)]
    spare = sorted(set(range(1408,2560))-set(targets))
    assert spare[0] == 1408
    prior = spare[0]
    extra = {}
    for i in [*range(600,1024), *range(595)]:
        lo = targets[i//5] if i < 595 else -1
        prior = next(c for c in spare if c > max(lo,prior))
        extra[i] = prior
    assert len(set(extra.values())) == 1019 and prior == 2545
    assert not set(extra.values()).intersection(targets)
    return targets, extra


def background(i):
    g = i//5 if i < 600 else i-480
    t = i%5 - 2 if i < 600 else 0
    return (1, *((g>>j)&1 for j in range(10)), t)


def parity_columns(g):
    for j in range(5):
        bits = 1 | ((j&1)<<1)
        for k,v in enumerate(background(5*g+j),4):
            bits ^= (v&1) << (2+(8*k)%32)
        yield bits, bits^(1<<(2+8*j)) if j<4 else bits


def kernel_size(columns):
    from functools import reduce
    from operator import xor
    return sum(reduce(xor,(v for j,v in enumerate(columns) if (mask>>j)&1),0)==0
               for mask in range(32))


def check(targets, extra):
    assert len(set(background(i) for i in range(1024))) == 1024
    assert all(4+len(background(i))==16 for i in range(1024))
    assert all(max(map(abs, background(i))) <= 2 for i in range(1024))
    assert 2*1024*14 < 112347 and 2*sum(128**j for j in range(5)) < count.Q//2
    assert {46,65} <= set(targets)
    assert all(0 <= j < 2560 for j in extra.values())
    assert (1024-len(extra))*2 <= 42
    assert all(5*g+j in extra for g,c in enumerate(targets) if c < 1408 for j in range(4))
    print("Tail scalar unit columns after subtracting column 1408", len(extra))
    print("Distinct entries in every column", len(set(map(background,range(1024)))))
    print("Upper bound on the combined rank deficit", 2*(1024-len(extra)))
    tested = 0
    for s in (18,132):
        for r in range(60):
            last,t = divmod(256*r+s+2*r,6)
            g = targets.index(last)
            assert t == 0
            previous = {(256*x+s+2*y)//6 for x in range(r+1) for y in range(r+1)
                        if (x,y) != (r,r)}
            assert all(c < last for c in previous)
            if r:
                assert s//6 in previous
            rows = range(5*g, 5*g+5)
            assert all(extra.get(i,2560)>last for i in rows)
            assert all(i//5==g for i in rows)
            assert all(background(i)[:-1]==background(5*g)[:-1] and
                       background(i)[-1]==i%5-2 for i in rows)
            assert len({(8*j+32*k)%2048 for j in range(4) for k in range(64)})==256
            before, after = zip(*parity_columns(g))
            assert kernel_size(before)==8 and kernel_size(after)==1
            tested += 1
    assert tested == 120
    print("All 120 prescribed groups have affine prefixes and four disjoint diagonal lanes.")
    print("Binary kernel size before and after the diagonal change", 8, 1)


def controls():
    assert (comb(64,31)*comb(33,10)).bit_length()-1+41 == 128
    assert 2**53*240*(21*25)**64 < 2**640 < 2**54*240*(21*25)**64
    cells = Counter()
    full = set()
    for x in product(range(-2,3),repeat=5):
        a = sum(x)
        b = sum((i-2)*v for i,v in enumerate(x))
        assert -10 <= a <= 10 and -12 <= b <= 12
        cells[a,b] += 1
        full.add((a,b,*(v%8 for v in x[:4])))
    possible = {(a,b) for a in range(-10,11) for b in range(-12,13)
                if abs(b) <= min(14-abs(a),20-2*abs(a))}
    assert cells.keys()==possible and len(cells)==341 and max(cells.values())>1
    assert 2**93*240*341**64 < 2**640 < 2**94*240*341**64
    assert len(full) == 5**5
    print("One coefficient, distinct summary pairs and largest fiber", len(cells),max(cells.values()))
    print("Rectangular and exact summary count give all-minor bounds 2^-53 and 2^-93.")
    print("Without separated diagonal lanes the two summaries can collide.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    targets,extra = placement()
    check(targets,extra)
    controls()
    with Path("placement").open("w") as f:
        for i in range(1024):
            print(*background(i), targets[i//5] if i<600 and i%5<4 else -1, extra.get(i,-1), file=f)
