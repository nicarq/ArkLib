from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
from windows import layouts, whole, left


def symbol(y,t):
    a,b=divmod(y,3)
    return (b,a+b,2*a+b,a)[t]%3


def placement():
    shift=0
    rows={}
    for t in range(4):
        for y in range(9):
            r=68+8*t+y
            u=(symbol(y,t)+shift)%3
            assert rows.setdefault(r,u)==u
        shift=rows[68+8*t+8]
    return rows


def entries(rows):
    data={}
    for r,u in rows.items():
        b,y=24+(r-68)//8,(r-68)%8
        indices=sorted(whole(b,y))
        for i in indices[1:4]:
            assert i not in data
            data[i]=u
        assert 11*indices[1]-left(b,y)>=11
    assert len(data)==99
    return data


def fixture():
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"reference"))
    from model import correct
    correct(Path("model/moving/points.hpp"),"2540b95841e65ff658d65e43a61261bd249dd9d8031b68dc9b51f8da308365bb",
            "entries.size()==56","(entries.size()==99 || entries.empty())")
    data=entries(placement())
    Path('root').write_text(''.join(f"{i} {c} 1\n" for i,c in sorted(data.items())))


def check():
    rows=placement()
    for y,z in combinations(range(9),2):
        assert sum(symbol(y,t)==symbol(z,t) for t in range(4))==1
    counts=Counter()
    for J,y in layouts():
        wins=[]
        for t in range(4):
            who={z:rows[68+8*t+z] for z in J}
            if sum(c==who[y] for c in who.values())==1:
                wins.append(t)
        assert len(wins)>=5-len(J)
        counts[len(wins)]+=1
    print("colors on rows 68 through 100","".join(map(str,rows.values())))
    print("number of isolating windows and marked set counts",sorted(counts.items()))
    print("nonzero root rows by head column",sorted(Counter(entries(rows).values()).items()))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    if sys.argv[1:]==["fixture"]:
        fixture()
    else:
        check()
