from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import ceil
from charge import columns, layout, parameters, prices

GROUPS = defaultdict(list)
for j in range(512):
    GROUPS[layout(j)].append(j)
CASES = tuple(GROUPS)
ROWS = sorted({x for plan in CASES for pair in plan for x in pair})


def covered(x):
    return {c for c in range((256*x+5)//6,(256*x+256)//6)}


def distribution(width,initial,loss,limit):
    rates = {}
    for k,plan in enumerate(CASES):
        sides = tuple(map(set,zip(*plan,strict=True)))
        a,b = (len(initial.intersection(side)) for side in sides)
        for x in range(max(0,a-loss),a+1):
            for y in range(max(0,b-loss),b+1):
                rates[k,x,y] = sum((columns(width,j,tuple(sorted((x,y)))) for j in GROUPS[plan]),F(0))
    tally = Counter()
    for bad in combinations(initial,loss):
        total = parameters[width][-1]
        remaining = initial.difference(bad)
        for k,plan in enumerate(CASES):
            a,b = (sum(x in remaining for x in side) for side in zip(*plan,strict=True))
            total += rates[k,a,b]
        tally[ceil(total*10**6)]+=1
    print("Width, initial, missing, choices, min/max ppm, within 1 percent",width,len(initial),
          loss,sum(tally.values()),min(tally),max(tally),sum(v for k,v in tally.items() if k<=10000))
    assert max(tally)<=limit


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    prices["setup"]()
    assert len(ROWS)==57 and len(CASES)==5
    tail = set(range(33,60))
    assert tail<=set(ROWS)
    for x in ROWS:
        assert covered(x)=={c for c in range(2560) if 256*x<=6*c and 6*c+5<256*x+256}
    packets = [covered(x) for x in sorted(tail)]
    assert sum(map(len,packets))==len(set.union(*packets))
    assert min(map(len,packets))==42 and min(set.union(*packets))==1408
    assert 1152-1003<4*42
    print("Full packets in tail rows",sorted(Counter(map(len,packets)).items()))
    for width,limits in [(64,(9116,9353,9691,10192,36522)),(23,(9577,9823,10173,10692,37900))]:
        for d in range(4):
            distribution(width,set(ROWS),d,limits[d])
        distribution(width,tail,3,limits[4])
