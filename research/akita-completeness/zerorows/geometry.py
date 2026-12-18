from collections import Counter
from functools import cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"reference"))
from model import schedule

Q = 2**32-99
D0 = set(range(16,64))
D1 = set(range(80,128))
D = D0 | D1
TARGETS = {j for j in range(256) if 27 <= j%64 < 47}
EARLY = tuple(range(33,57))
LATE = tuple(range(66,109))


def visible(c):
    return {(6*c+t)%256 for t in range(6)}


def unrestricted(c):
    return visible(c).isdisjoint(D | TARGETS)


def free_columns():
    return tuple(c for c in range(2560) if (c<1408 or c>=2434) and unrestricted(c))


def erased(k):
    return [c for c in range(1410,2432) if visible(c).isdisjoint(D)][:k]


def copies(k):
    assert 0<=k<=21
    return {*range(max(0,k-10)), *range(max(1013,1023-k),1024)}


def tags(k):
    omitted = set(erased(k))
    shared = copies(k)
    singletons = iter(c for c in range(1410,2433) if c not in omitted)
    result = [2433 if i in shared else next(singletons) for i in range(1024)]
    assert next(singletons,None) is None
    assert len(result)==1024
    return result


def t1_cell(b,r,i):
    return (1024*b+r+512*i-15808)//128


@cache
def images(r):
    cells = [(b,i,t1_cell(b,r,i)) for b in (19,20,21,22,24,25,26,27,28) for i in (0,1)]
    selected = [(b,i,x) for b,i,x in cells if 34<=x<=57 or 68<=x<=108]
    mates = [x for b,i,x in cells if (b,i,x) not in selected and
             any(bb==b for bb,_,_ in selected)]
    assert all(x in (30,31,32,58,59,60) for x in mates)
    assert len({x for b,i,x in selected})==16
    assert all(sum(t==i for _,t,_ in selected)==8 for i in (0,1))
    assert sum(x<=57 for b,i,x in selected)==6
    assert all(x in LATE for _,_,x in selected if x>57)
    return tuple(x for b,i,x in selected),tuple(mates)


def source(r,b,i):
    index = 1024*b+r+512*i
    return index//48,index//16%3,index%16


def clean(j):
    return 0<=j<128 or 195<=j<256


@cache
def front(r):
    groups = [[],[]]
    for b in range(12):
        sides=[source(r,b,i) for i in (0,1)]
        if all(clean(j) for j,d,s in sides):
            for i,(j,d,s) in enumerate(sides):
                if d==0:
                    groups[i].append(b)
    n=min(map(len,groups))
    assert n in (2,3)
    return tuple((b,i) for i,group in enumerate(groups) for b in group[:n])


@cache
def anchors(j):
    eligible=[]
    for r in LATE:
        i,u=divmod(256*r+j-16768,11)
        g,d=divmod(8*u,11)
        if d<=2:
            assert 11<=i<=1012 and g<8
            eligible.append((r,i,g))
    assert len(eligible)>=11
    return tuple(eligible[:11])


def native(r,j):
    s=256*r+j
    if not 16768<=s<28032:
        return set()
    return {divmod((8*(s-16768)+k)//11,8) for k in range(8)}


def check_layout():
    assert schedule()==[(8,6),(16,3),(16,3),(32,2)]
    record=(ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")
    assert record[:2]==["fp32_dense","final=30:1;precommitted="] and record[5]=="73231"
    assert 109*256+128==28032 and 128+67==195
    for r in range(512):
        selected,mates=images(r)
        assert 57 not in selected or not mates
        assert 60 not in mates or r>=448
        assert all(x>=0 and x<109 for x in selected)
        choices=front(r)
        assert len(set(b for b,_ in choices))==len(choices)
        cols=[source(r,b,i)[0] for b,_ in choices for i in (0,1)]
        assert len(cols)==len(set(cols)) and all(clean(j) for j in cols)
        assert min((b-a)%256 for a in cols for b in cols if a!=b)>=10
        assert all(source(r,b,i)[1]==0 for b,i in choices)
        for b,i in choices:
            j=source(r,b,i)[0]
            for x,h,g in anchors(j):
                assert native(x,j)=={(h,g)}
                assert all((h,g) not in native(y,c) for c in cols for y in range(65,110)
                           if abs(256*(x-y)+j-c)<=2 and (x,j)!=(y,c))
        assert len({(h,g) for b,i in choices for _,h,g in anchors(source(r,b,i)[0])})==11*len(choices)
    counts=Counter(8+len(front(r))//2 for r in range(512))
    assert counts=={10:96,11:416}
    print("Profile bytes, independent T1 layouts, matched counts",record[5],len(set(map(images,range(512)))),sorted(counts.items()))
    print("T1 selected rows and other halves", sorted(set(map(images,range(512)))))
    print("Suffix excluded, eleven separate native groups per low cell")


def check_tags():
    free=free_columns()
    assert sum(c<1408 for c in free)==550
    assert 45 not in free and divmod(6*45,256)==(1,14)
    assert 14 not in D|TARGETS
    assert divmod(6*1410,256)==(33,12) and divmod(6*2432,256)==(57,0)
    assert divmod(6*2433+5,256)==(57,11)
    assert not (set(range(12)) & (D|TARGETS))
    for a in range(4):
        use=D0 if a else D1
        repair=set(range(16,256))-set(range(64*a+14,64*a+53))
        assert use<=repair
    read={(256*r+j-16768)//11 for r in LATE for j in range(256)}
    assert read==set(range(11,1013))
    assert copies(21)==set(range(1024))-read
    for k in range(22):
        locations=tags(k)
        counts=Counter(locations)
        assert len(counts)==1024-k and counts[2432]==1
        assert counts[2433]==k+1 and all(counts[locations[i]]==1 for i in read)
        assert not read&copies(k)
        assert not set(free)&set(locations)
        for band in (D0,D1):
            for residue in range(3):
                rows=[x for x in EARLY if x%3==residue]
                cols=[j for j in sorted(band) if (256*rows[0]+j)%6==0]
                cells={(256*x+j)//6 for x in rows for j in cols}
                assert len(rows)==len(cols)==8 and len(cells)==64
                assert all(counts[c]==1 for c in cells)
        for c in erased(k):
            assert visible(c).isdisjoint(D)
    assert 2*7**2<Q and 2*127**2<Q
    print("Independent late indices",min(read),max(read),"unused",len(copies(21)))
    print("Tag ranks 1003 through 1024, arbitrary columns before and after the tags",550,len(free)-550)
    print("Two repair windows, three independent 8 by 8 minors each, last singleton at slot 14592")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_layout()
    check_tags()
