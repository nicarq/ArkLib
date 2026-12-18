from itertools import combinations
from math import gcd

PERIODS = (1,2,4,8,16)


def targets(a):
    return range(64*a+27,64*a+47)


def free(a):
    return [j for j in range(16,256) if not 14<=j-64*a<53]


def components(n,edges):
    parent=list(range(n))
    def root(x):
        while x!=parent[x]:
            x=parent[x]
        return x
    for i,j in edges:
        x,y=root(i),root(j)
        parent[max(x,y)]=min(x,y)
    return [root(x) for x in range(n)]


def residual(a,early,late):
    def rank(slots):
        edges=((early[j],256+j%late) for j in slots)
        return 256+late-len(set(components(256+late,edges)))
    return rank(free(a)+list(targets(a)))-rank(free(a))


def edges(g,s):
    assert 0<=g<16 and s in range(22,176,22)
    pairs=[(j,(j+s)%176) for j in range(g,176,16)]
    assert len({i for pair in pairs for i in pair})==22
    return pairs


def peel(a):
    holes=set(range(176))-{j%176 for j in free(a)}
    assert all(any(j%22==u for j in free(a)) for u in range(22))
    record=[]
    while holes:
        options=[]
        for g,h in combinations(range(16),2):
            if (h-g)%2:
                continue
            s=next(v for v in range(22,176,22) if (g+v)%16==h)
            pairs=edges(g,s)
            active=sum(x in holes or y in holes for x,y in pairs)
            removed={j for pair in pairs if any(i not in holes for i in pair)
                       for j in pair if j in holes}
            if active<=3 and removed:
                options.append((-len(removed),active,g,s,removed))
        assert options
        _,m,g,s,remove=min(options)
        holes-=remove
        record.append((g,s,m,len(holes)))
    return record


def periodic():
    for p in PERIODS[:-1]:
        classes={0:[],1:[],2:[]}
        for d in range(1,43):
            n=6*d
            if d%11==0 or n+11*p-gcd(n,11*p)>256:
                continue
            ids=[j%n for j in range(256)]
            h=max(residual(a,ids,11*p) for a in range(4))
            if h in classes:
                classes[h].append(d)
        print("Period, zero loss periods, one, two",p,*classes.values())
        assert 5 in classes[0]
    for d in (1,3,5):
        n=6*d
        early=[j%n for j in range(256)]
        losses=[residual(a,early,176) for a in range(4)]
        assert losses[0]<=3 and losses[3]<=3
        for a in (1,2):
            allowed=set(free(a))
            eq=components(n,((j%n,(j+176)%n) for j in allowed if j+176 in allowed))
            assert len(set(eq))==2 and all(eq[i]==eq[i%2] for i in range(n))
        print("Period 16, column period and initial losses",d,*losses)
    for a in (1,2):
        trace=peel(a)
        assert len(trace)==14 and trace[-1][-1]==0
        print("Target, shift tests (orbit, step, possible differences, holes)",a,trace)


def partial_columns(p):
    assert p in PERIODS[:-1]
    pairs=[]
    for a in range(4):
        sign=1 if a<2 else -1
        for j in targets(a):
            if p==8:
                pairs.extend([(j,j+42*sign),(j+88*sign,j+130*sign)])
                assert {j+k*sign for k in (42,88,130)}<=set(free(a))
            else:
                pairs.append((j,j+132*sign))
                assert j+132*sign in free(a)
    start=3 if p==8 else 0
    cycle=[start+j*24 for j in range(11)]
    assert {j%(11*p) for j in cycle}==set(range(start,11*p,p))
    pairs.extend((start,j) for j in cycle[1:])
    assert all((i-j)%6==0 for i,j in pairs)
    labels=components(2560,(((256*r+j)//6,(256*r+k)//6)
                            for j,k in pairs for r in range(60)))
    def key(j):
        return j%6,tuple(labels[(256*r+j)//6] for r in range(60))
    names={}
    early=[names.setdefault(key(j),j) for j in range(256)]
    assert all(early[j]==early[k] for j,k in pairs)
    assert all(residual(a,early,11*p)==0 for a in range(4))
    return labels


def layout():
    for p in PERIODS:
        length=11*p
        assert (256%p,16768%p,gcd(256,length),gcd(1024,length))==(0,0,p,p)
        assert length<=224 and 704%length==0
        for i in range(p):
            orbit=[(i+16*p*r)%length for r in range(11)]
            assert {k%11 for k in orbit}==set(range(11))
            for t in range(8):
                assert sum((8*(j%11)+t)%11==10 for j in orbit)==1
        for j in range(640):
            assert 640<=j+704<1408
            assert (j//11+64)%p==(j//11)%p
            assert 8*(j+704)//11-8*j//11==512
        for i in range(11,22):
            assert 66<=55+i<=76 and 93<=82+i<=103
            assert (82+i-55-i)%11==5
        assert {(5*j)%11 for j in range(11)}==set(range(11))
        assert {((256*x+j-16768)%length) for x in range(66,77)
                for j in range(224,256)}==set(range(length))
        assert 224+p<=255
        for r in range(66,98):
            assert (256*(r+11)-16768)%length==(256*r-16768)%length
        if p<16:
            labels=partial_columns(p)
            assert len(set(labels))==(900 if p==8 else 1360)
            tail=set(labels[1408:])
            assert len(tail)>p and set(labels[:1408])-tail
            print("Row period, free column classes, tail classes",p,len(set(labels)),len(tail))
    print("All five periods preserve the two ordinary products under the 704-address shift.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    layout()
    periodic()
