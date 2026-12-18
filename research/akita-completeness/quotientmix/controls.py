from collections import Counter
from fractions import Fraction as F
from itertools import product


def rank(rows,q):
    basis = {}
    for values in rows:
        y = list(values)
        for i,x in enumerate(y):
            if not x:
                continue
            if i not in basis:
                basis[i]=[(z*pow(x,-1,q))%q for z in y]
                break
            y=[(a-x*b)%q for a,b in zip(y,basis[i],strict=True)]
    return len(basis)


def hankel():
    for n,q in [(3,5),(4,3),(5,2)]:
        counts = Counter()
        for c in product(range(q),repeat=2*n-1):
            h = [c[i:i+n] for i in range(n)]
            counts[rank(h,q)]+=1
        for r in range(n):
            assert sum(counts[i] for i in range(r+1))==q**(2*r)
        print("Hankel size, field, exact counts by rank",n,q,[counts[r] for r in range(n+1)])
    q,n = 5,4
    matrices = [[c[i:i+n] for i in range(n)] for c in product(range(q),repeat=2*n-1)]
    low = [h for h in matrices if rank(h,q)<=2]
    pairs=0
    for i in (0,1):
        fronts=[a for a in low if not any(a[0][:i]) and a[0][i]==1]
        for j in (1,2):
            backs=[b for b in low if not any(any(row) for row in b[:n-j]) and b[n-j][-1]==1]
            for a,b in product(fronts,backs):
                if i+1+j<=2:
                    continue
                bad=0
                for t in range(q):
                    h=[[(x+t*y)%q for x,y in zip(v,w,strict=True)] for v,w in zip(a,b,strict=True)]
                    bad+=rank(h,q)<i+1+j
                assert bad<=j
                pairs+=1
    assert pairs>0
    print("Separated leading and trailing pivot pairs",pairs)


def common():
    for n in (3,4):
        rows=list(product(range(2),repeat=2))
        space=list(product(rows,repeat=n))
        def redundant(x,i,j):
            keep = [x[k] for k in range(n) if k not in {i,j}]
            return rank(keep,2)==rank(keep+[x[i]],2)
        def info(x):
            drops={i for i in range(n) if rank(x[:i]+x[i+1:],2)==n-1}
            return drops,{(i,j) for i in range(n) for j in range(n) if i!=j and redundant(x,i,j)}
        stats=list(map(info,space))
        failures=0
        for (a,u),(b,v) in product(stats,repeat=2):
            if not a&b:
                assert any((j,i) in (u|v) for i,j in u|v)
                failures+=1
        print("Rows, pairs of binary matrices, no common deletion",n,len(stats)**2,failures)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def adaptive():
    q=5
    points=list(product(range(q),repeat=3))
    n=len(points)
    enc = [tuple(pow(z,3,q) for z in x) for x in points]
    assert set(enc)==set(points)
    restrictions=[(1,2,0),(0,1,2)]
    modes={tuple(t*x%q for x in b) for t in range(q) for b in restrictions}
    assert len(modes)==2*q-1
    acc = Counter()
    worst=[]
    fixed=[]
    for seed in points:
        raw=[dot(seed,v)%q for v in enc]
        local=[]
        for b in restrictions:
            counts=Counter((dot(b,x)%q,y) for x,y in zip(points,raw,strict=True))
            for t in range(q):
                assert sum(counts[t,y] for y in range(q))==q*q
                z=q*sum(counts[t,y]**2 for y in range(q))-q**4
                tv=F(sum(abs(counts[t,y]-q) for y in range(q)),2*q*q)
                assert 4*tv**2 <= F(z,q**4)
                local.append((z,tv))
        worst.append(max(t for _,t in local))
        fixed.append(local[0][1])
        bound = 0
        for b in modes:
            for d in range(1,q):
                samples=Counter((d*y+dot(b,x))%q for x,y in zip(points,raw,strict=True))
                energy=F(q*sum(v*v for v in samples.values())-n*n,q-1)
                acc[b,d]+=energy
                bound+=energy
        assert max(z for z,_ in local)*q**2<=q*bound
    assert set(acc.values())=={n*n}
    assert len(acc)==len(modes)*(q-1)
    assert sum(fixed)<sum(worst) and 4*(sum(worst)/n)**2<=F(q*len(modes)*(q-1),n)<4
    print("Fixed and adaptive mean TV, squared bound",sum(fixed)/n,sum(worst)/n,F(q*len(modes)*(q-1),4*n))
    print("All",len(acc),"character energies match. Worst coset checked for each of",n,"seeds.")
    mass=Counter(x[0] for x in points if x[1]<2 or not x[0])
    zero=F(0)
    original=[F(mass[y],sum(mass.values())) for y in range(q)]
    overlap=[min(p,F(1,q)) for p in original]
    assert 1-sum(overlap)==sum(abs(p-F(1,q)) for p in original)/2
    assert sum((p*y**6 for y,p in enumerate(overlap)),zero)<=F(sum(y**6 for y in range(q)),q)
    assert max(original)>F(1,q)
    print("Overlap cost",1-sum(overlap))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    hankel()
    common()
    adaptive()
