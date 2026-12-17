from collections import Counter
from functools import lru_cache
from itertools import combinations
from fractions import Fraction as F
from math import comb,prod,ceil
from pathlib import Path
import json,sys
from count import sizes

def data(b):
    read={i//8 for i in range(11*b,11*b+11)}
    h={j%256 for j in read}
    b0={i//8 for i in range(88*(b%128),88*(b%128+1))}
    return read,b0,h

def verify(t):
    rows=[data(b) for b in range(1024)]
    chosen={}
    for b,(d,c,_) in enumerate(rows):
        blocked=d|c|set(range(32))
        starts=Counter(x//8 for x in range(11*b,11*b+11))
        options=[(n,x%256) for x,n in starts.items() if x>=256 and n>=6 and x%256 not in blocked]
        options.extend((9,j%256) for j in range(16768+11*b,16779+11*b) if j//256<=68 and j%256 not in blocked)
        if options:chosen[b]=max(options)
    labels=set(chosen)
    assert len(labels)==791 and Counter(n for n,h in chosen.values())=={9:76,6:180,7:176,8:359}
    conflicts={b:{k for k,(d,c,_) in enumerate(rows) if chosen[b][1] in c|d} for b in labels}
    for size in (1,2):
        pairs=Counter()
        for s in combinations(labels,size):
            block=set.union(*(conflicts[b] for b in s))
            if block.intersection(s):continue
            addr={chosen[b][1] for b in s}
            pairs[len(addr),len(block&labels),len(block-labels)]+=1
        assert pairs==t[size]
    links={i:sum(1<<j for j in labels if j<i and j not in conflicts[i] and i not in conflicts[j]) for i in labels}
    triangles=sum((links[i]&links[j]).bit_count() for i in labels for j in labels if links[i]>>j&1)
    assert sum(t[3].values())==triangles

@lru_cache(None)
def avoid(h):
    return prod(F(comb(2560-h,n),comb(2560,n)) for n in sizes)

def failure(t,m):
    total=comb(791,m)*comb(233,6-m)
    count=F(total)
    for j in range(1,min(3,m)+1):
        ways=Counter()
        for (h,x,y),v in t[j].items():
            ways[h]+=v*comb(791-x-j,m-j)*comb(233-y,6-m)
        moment=sum(v*avoid(h) for h,v in ways.items())
        assert 0<=moment<=total*comb(m,j)
        count+=(-1)**j*comb(min(3,m),j)*moment/comb(m,j)
    assert 0<=count<=total
    return count/comb(1024,6)

def no_singletons(width,draws=sizes,universe=2560):
    dp=Counter({(0,0):1})
    for n in draws:
        nxt=Counter()
        for (a,b),mass in dp.items():
            for i in range(min(a,n)+1):
                for j in range(min(b,n-i)+1):
                    scale=mass*comb(a,i)*comb(b,j)
                    for k in range(min(width-a-b,n-i-j)+1):
                        ways=scale*comb(width-a-b,k)*comb(universe-width,n-i-j-k)
                        if ways:nxt[a-i+k,b+i]+=ways
        assert sum(nxt.values())==sum(dp.values())*comb(universe,n)
        dp=nxt
    return F(sum(v for (a,b),v in dp.items() if a==0),sum(dp.values()))

def report(path):
    t=[Counter() for _ in range(4)]
    for line in path.read_text().splitlines():
        i,h,x,y,v=map(int,line.split())
        t[i][h,x,y]+=v
    verify(t)
    costs=[failure(t,m) for m in range(7)]
    lack=sum(costs)
    q=2**32-99
    assert 6*1365<32*256<=6*1366
    assert 16768+708*11+10<96*256<=16768+709*11+10
    assert all((15808+128*r+a)//1024==23 for r in range(61,69) for a in range(64))
    assert all((12288+32*r+a)//1024==12+r//32 for r in range(110) for a in range(32))
    c=Counter(sum(all((i in s)==(i in t) for i in range(4)) for t in combinations(range(9),2)) for s in combinations(range(9),3))
    assert no_singletons(4,(3,2),9)==F(sum(i*n for i,n in c.items()),comb(9,3)*comb(9,2))
    z=no_singletons(1366)+no_singletons(1194)
    assert (11*745)//8>=1024 and (11*1023+10)//8<9*256
    early_t=F(comb(36,6),comb(1024,6))
    tail=F(14*6+12*110,q**4)+F(6,q**2048)+F(1,q**1024)
    digits=6*(14*F(8**5,q)**4+F(8**7,q)**256)
    risk=lack+early_t+z+tail+digits
    assert risk<F(1118,10**6)
    print(json.dumps(dict(candidates=791,compatible=[sum(t[i].values()) for i in (1,2,3)],
        loss_parts=[float(x) for x in costs],missing_slot= str(lack),slot_ppm=ceil(lack*10**6),
        middle_blocks=float(early_t),digit_zero=float(digits),response_positions=float(z),small_terms=float(tail),
        fail_ppm=ceil(risk*10**6),below_one_percent=risk<F(1,100)),indent=2))
if __name__=='__main__':report(Path(sys.argv[1]))
