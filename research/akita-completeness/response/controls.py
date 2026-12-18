from collections import Counter
from itertools import product


def rank(vectors):
    pivots = {}
    for v in vectors:
        row = [x%5 for x in v]
        for col in range(len(row)):
            if not row[col]:
                continue
            if col not in pivots:
                scale = pow(row[col],-1,5)
                pivots[col] = [scale*x%5 for x in row]
                break
            row = [(x-row[col]*y)%5 for x,y in zip(row,pivots[col],strict=True)]
    return len(pivots)


def product_check():
    def move(p,k):
        return [0]*k+list(p)+[0]*(3-k)
    def paired(rows, sigma):
        d = rank(rows)
        constraints = [[v[i+1]-sigma*v[i] for i in range(0,len(v),2)] for v in rows]
        return d,d-rank(constraints)
    count = 0
    bad = 0
    for p in product(range(5),repeat=4):
        q = (p[1],p[2],p[3],p[0])
        cols = [move(poly,j) for poly in (p,q) for j in range(4)]
        for sigma in (2,3):
            all_rows = list(zip(*cols,strict=True))
            d,t = paired(all_rows,sigma)
            assert 2*t<=d
            cyclic = [[all_rows[i][j]+(all_rows[i+4][j] if i<3 else 0)
                        for j in range(8)] for i in range(4)]
            d,t = paired(cyclic,sigma)
            bad += 2*t>d
            count += 1
    assert count == 1250 and bad > 0
    print("ordinary paired dimensions",count,"cases, cyclic wrap breaks",bad)


def conditioned():
    def dot(v,w):
        return sum(x*y for x,y in zip(v,w,strict=True))%5
    base = (1,1,1)
    fresh = (1,2,1)
    laws = Counter((dot(base,u),dot(fresh,u)) for u in product(range(5),repeat=3))
    assert len(laws)==25 and set(laws.values())=={5}
    equal = Counter((dot(base,u),dot(base,u)) for u in product(range(5),repeat=3))
    assert len(equal)==5 and set(equal.values())=={25}
    assert all(dot(v,(1,0,-1))==0 for v in (base,fresh))
    print("25 equal fibers for fresh values, repeated observation leaves 5 diagonal fibers")


def mask_test():
    def pair(mask,x):
        u,v = mask
        a,b = x
        return u*a-v*b,u*b+v*a
    masks = ((1,0),(0,1),(-1,0),(0,-1))
    n = 0
    for c,d in product(masks,repeat=2):
        diff = tuple(x-y for x,y in zip(c,d,strict=True))
        before = list(product(range(-4,4),repeat=2))
        possible = {tuple(j%256 for j in pair(diff,t)) for t in before}
        assert len(possible)==(1 if c==d else 64)
        n += c!=d
    assert len({(2*x)%8 for x in range(-4,4)})<8
    print(n,"distinct mask pairs recover all 64 short inputs, equal masks lose everything")


if __name__ == "__main__":
    product_check()
    conditioned()
    mask_test()
