from collections import Counter
from fractions import Fraction as F
from itertools import product

from averages import main_patterns, site_mean, table
from layout import plans, pair, ROWS


def rank(rows, q=331):
    pivots = {}
    for row in rows:
        a = [v%q for v in row]
        for j,v in enumerate(a):
            if not v:
                continue
            if j not in pivots:
                inv = pow(v,-1,q)
                pivots[j] = [w*inv%q for w in a]
                break
            a[j:] = [(w-v*b)%q for w,b in zip(a[j:],pivots[j][j:],strict=True)]
    return len(pivots)


def rotations():
    offsets = sorted({pair(plans(r)[0].start,r)[0] for r in ROWS})
    total = 0
    for gap in range(5):
        slots = [(6*gap+i)%30 for i in range(12)]
        even = [i for i in slots if i%2==0]
        fixed = [[(j+t)%2 for j in range(30)] for t in (0,1)]
        for pattern in product((-1,0,1),repeat=6):
            if not any(pattern):
                continue
            data = [0]*30
            for i,v in zip(even,pattern,strict=True):
                data[i] = v
            for a in offsets:
                rows = [[data[(j+256*(a+4*i))%30] for j in range(30)] for i in range(8)]
                assert rank(rows+fixed)==10
                total += 1
    assert rank([[1]*30 for _ in range(8)])==1
    print("two adjacent residues, rotation tests modulo 331",total)
    for digits in ((1,0,0,0,0,0),(1,0,-1,0,0,0),(1,0,1,0,1,0)):
        rows = [[digits[(j+256*i)%6] for j in range(6)] for i in range(3)]
        z = sum(x*8**i for i,x in enumerate(digits))
        assert (rank(rows)==3) == (z%3!=0)
    print("rank drops at -63 and 4161, full rank at 1")


def packing():
    for m in (2,4):
        limits = dict(main_patterns(m))
        for sites in product(range(3),repeat=m):
            count = Counter(sites)
            for s in (-1,1):
                a,b,c = count[0],count[1],s*count[2]
                coeffs = tuple(sorted(abs(x) for x in (a,b-c,b+c) if x))
                assert limits[coeffs]>=a+2*(b+abs(c))
    for coeffs in ((1,1),(1,1,1,1),(2,1,1),(1,5),(2,2),(6,)):
        values = table(8)
        direct = 0
        for signs in product((-1,1),repeat=len(coeffs)):
            data = [tuple(k*s*x for x in range(-8,8)) for k,s in zip(coeffs,signs,strict=True)]
            direct = max(direct,sum(values[sum(t)%128] for t in product(*data)))
        assert site_mean(coeffs,8)==F(direct,10**12*16**len(coeffs))
    a = table(8)[:16]
    assert 16*sum(x*x for x in a)>sum(a)**2
    print("site enumeration, direct digit sums and repeated-input control")


def overlaps():
    first = [(k,) for k in range(16)]+[(k+64,) for k in range(16)]
    pairs = [(k+16*j,k+128-16*j) for k in range(16) for j in range(1,4)]
    packed = {i:group for group in first+pairs for i in group}
    assert set(packed)==set(range(128))
    for r in ROWS:
        early,late = plans(r)
        for i in (0,1):
            for region in (early,late):
                use = Counter()
                for b in region:
                    row = pair(b,r)[i]
                    row = row%3 if region==early else row
                    for site in range(126):
                        use.update((row,k) for k in packed[site])
                assert max(use.values()) == (6 if region==early else 2)
    print("all 512 multiplicity checks, early 6 and late 2 per occurrence")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    rotations()
    packing()
    overlaps()
