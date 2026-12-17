from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from defect.bounds import Q, TRANSFER, list_risk, tail


def positions(a):
    return [64*a+8*r+j for r in (0,3) for j in range(28,36)]


def local(a):
    return {128*b+j//11 for b in range(8) for j in positions(a)}


def patterns(step=8):
    out=[(i,) for i in range(1024)]
    pairs=combinations(range(640,1024),2)
    out.extend(next(pairs) for _ in range(1408-1024))
    out.append(())
    out.extend((j,j) for j in range(640) if j%step)
    out.extend(next(pairs) for _ in range(2560-len(out)))
    return out


def dense():
    cols=patterns()
    for i in range(1024):
        yield bytes(1+column.count(i) for column in cols)


def certify(cols,poly):
    assert len(cols)==len(set(cols))==2560
    assert all(c==tuple(sorted(c)) and all(0<=i<1024 for i in c) for c in cols)
    assert cols[:1024]==[(i,) for i in range(1024)] and 1025%Q
    assert cols[1408]==()
    included={i for i in range(640) if (i,i) in cols[1408:]}
    assert all(all(i in included or i>=640 for i in c) for c in cols[640:])
    assert all(all(i>=640 for i in c) or len(c)==2 and c[0]==c[1] for c in cols[1408:])
    lost=set(range(640))-included
    assert len(lost)>16
    budgets=[]
    for a in range(10):
        positions_a=positions(a)
        n=len(set(positions_a)&lost)
        m=2*(n+5*(a<4))
        assert m<=(18 if poly else 22)-3*(a==0),"rank"
        budgets.append(m)
    return 1024-(384+len(included)+1),budgets


def report():
    assert 6*128==3*256 and 42*6<=256<43*6
    idx=[*range(42),*range(128,170)]
    assert len(set(idx))==84
    for k in range(42):
        for d in range(6):
            assert divmod(6*(k+128)+d,256)==(3,6*k+d)
    counts=[len(local(a)) for a in range(10)]
    assert max(counts)==32
    print("local rows",counts,"minimum quotient dimension",42-max(counts))
    for r in range(33):
        assert 75-2*r>42-r>=10
    assert 74-2*32==42-32
    print("rank 75 suffices at every offset, rank 74 does not imply the dimension inequality")
    data=list(dense())
    assert len(set(data))==1024 and len(set(zip(*data)))==2560
    assert all(set(row)<={1,2,3} for row in data)
    assert 3*sum(128**j for j in range(5))<Q//2
    print("1024 distinct rows, 2560 distinct columns, scalar bytes",sha256(b"".join(data)).hexdigest())
    hit=40*F(1,2**128)
    moment=tail(10,427000,207,95)
    for poly,step in [(False,4),(True,8)]:
        example=patterns(step)
        gap,ms=certify(example,poly)
        assert 2*gap>80 and 2*gap==2*(640//step-1)
        print("stride",step,"rank loss per factor",gap,"projected ranks at most",ms)
        c=4599+2047*poly
        m=22-4*poly
        regular=list_risk(1,m,c,4096,0)
        binary=list_risk(1,m-3,c+255,4096,8192)
        assert max(regular,binary)<F(1,2**2118)
        assert list_risk(1,m+1,c,4096,0)>1
        assert list_risk(1,m-2,c+255,4096,8192)>F(1,2**90)
        pre=9*regular+binary+hit
        assert TRANSFER*pre<F(1,2**122)
        assert TRANSFER*(moment+pre)<F(1,2**94)
        assert F(1,2**90)+TRANSFER*(moment+pre)<F(1,2**89)
        print("ordinary cost",c,"regular cap",m,"first cap",m-3,"136-image tail below 2^-89")
    try:
        certify(patterns(4),True)
    except AssertionError as e:
        assert str(e)=="rank"
        print("rejected wider losses for polynomial case")
    else:
        raise AssertionError("expected rank failure")


if __name__=="__main__":
    report()
