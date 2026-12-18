from hashlib import sha256
from math import factorial,comb
import sys

from row_selection import BAD, F, Q, RANK_LOSS, ROOT, SITES, choose, free_words, layout
sys.path.insert(0,str(ROOT/"response"))
from layout import ANCHORS, compression_indices

SLOTS=tuple(1420+5*i for i in range(54))
ANCHOR_COLUMN=1690
AVAILABLE=sorted(set(SITES)-BAD)


def coefficients(r):
    return tuple((pow(r-68,k,43)+21)%43-21 for k in range(6))


def rank(rows):
    pivots={}
    for row in rows:
        x=list(row)
        for j in range(len(x)):
            if x[j]%Q==0:
                continue
            if j not in pivots:
                inv=pow(x[j],-1,Q)
                pivots[j]=[(v*inv)%Q for v in x]
                break
            x=[(a-b*x[j])%Q for a,b in zip(x,pivots[j],strict=True)]
    return len(pivots)


def digits_at(i,selected):
    row=[1]*2560
    if i in selected:
        x,k=selected[i]
        for j,a in enumerate(coefficients(x)):
            row[SLOTS[6*k+j]]+=2*a
    if i in ANCHORS:
        row[ANCHOR_COLUMN]+=1
    return row


def root():
    assert factorial(6)*21**5<Q and len(AVAILABLE)==37
    assert all(coefficients(r)[0]==1 and max(map(abs,coefficients(r)))<=21 for r in AVAILABLE)
    selected={}
    for x in AVAILABLE:
        options=sorted(set(free_words(x))-set(ANCHORS))
        assert len(options)>=9
        for k,i in enumerate(options[:9]):
            assert i not in selected and i%128 not in range(2,24)
            assert 256*x+32<=16768+11*i and 16768+11*i+10<256*(x+1)
            selected[i]=(x,k)
    assert len(selected)==333
    matrix=[]
    sha=sha256()
    for i in range(1024):
        row=digits_at(i,selected)
        assert 0 not in row and min(row)>=-64 and max(row)<=63
        assert all(v==1 for j,v in enumerate(row) if j%5)
        assert all(abs(v+sum(128**k for k in range(1,5)))<Q//2 for v in row[::5])
        assert all(x==row[2559] for x in row[:1408])
        sha.update(bytes(v%256 for v in row))
        matrix.append([row[2559],*(row[j] for j in SLOTS),row[ANCHOR_COLUMN]])
    assert rank(matrix)==56
    for a in range(10):
        assert not compression_indices(a).intersection(ANCHORS)
    assert all(v[-1]==1+(i in ANCHORS) for i,v in enumerate(matrix))
    print("matrix rank, nonzero entries, SHA-256 of row-major signed bytes",rank(matrix),1024*2560,sha.hexdigest())
    return selected


def test(selected):
    requests=set()
    for r in range(512):
        table=layout(r)
        for mask in range(1,16):
            sub=choose(table,mask,True)
            requests.add(tuple(sorted(table[b][c] for b in sub for c in range(4) if mask>>c&1)))
    for group in requests:
        assert len(group)==rank(map(coefficients,group))
        for r in group:
            touched={(256*r+j-16768)//11 for j in range(32,256)}
            assert sorted(selected[i] for i in touched if i in selected)==[(r,k) for k in range(9)]
    assert any(len(g)==6 for g in requests)
    assert rank([coefficients(68)]*6)==1
    cost=6*2048+9*511
    assert 8*2048<cost<9*2048
    assert F(sum(comb(41,n) for n in range(1,7)),Q**(9*2048-cost))<RANK_LOSS
    print("distinct T1 requests, available scalar dimension, cost",len(requests),9*2048,cost)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    test(root())
