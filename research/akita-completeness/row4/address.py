"""Positions for the opening commitment and two compression maps."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
import json,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'midrows'))
from locations import slots,allowed,OPEN,TAPS,path,fold_rows
from layout import BIG_P,BIG_T0
q=2**32-99
Q=q**4
ROWS=(0,3,4,5)
def face(lost,value):
    if lost in (0,7,8,9,10,11) and value==1:return []
    for a in (16,32):
        for axes in combinations([i for i in range(4) if i+1!=lost],3):
            for b in range(a,a+16):
                rs=[b]+[b^(1<<i) for i in axes]
                if all(lost<0 or (2*r>>lost)&1==value for r in rs):return rs
    raise ValueError((lost,value))

def report():
    loc=[(b,v,face(b,v)) for b in range(12) for v in (0,1)]
    assert sum(not r for _,_,r in loc)==6
    assert all(2*r+1 in TAPS for _,_,rs in loc for r in rs)
    assert F(66*4,Q**2)+F(q**8,Q**4)*(1+F(24,Q))<F(1,2**247)
    assert 192+(4*128+2048+4*256+256)*8//128==432
    lanes=[432]
    for width in [32*1024,32*256,8*128,8*128,32*128,32*128,8*64,8*64]:
        lanes.append(lanes[-1]+width//128)
    assert lanes==[432,688,752,760,768,800,832,836,840]
    j={r:set(i//3 for i in range(r*512,(r+1)*512)) for r in ROWS}
    assert j[4]==set(range(682,854))
    assert j[4]&j[3]=={682} and j[4]&j[5]=={853}
    assert all(3*i//512==(3*i+2)//512 for r in ROWS for i in j[r]-{682,853,170})
    late=set(slots())|{109}
    allj=set.union(*j.values())
    keep={r for r in late if {(15808+r*128+d)%1024 for d in range(128)}&allj}
    inactive=(keep|{r for r in late if r>=82})-OPEN
    assert len(keep)==21 and len(inactive)==17
    assert set(range(33,120,2))==TAPS
    assert TAPS.isdisjoint(BIG_T0|BIG_P)
    assert {fold_rows(h)[3] for h in TAPS}==OPEN
    assert all(fold_rows(2*r)[3] in OPEN for r in range(16,60))
    assert all(h>=32 and h//2 in range(16,60) for h in TAPS)
    low=[]
    for a in range(4):
        full=[sum((r*512+16*(h%32)+c)%3==0 for h in allowed(a) for c in range(14)) for r in ROWS]
        dim=256*(2+int(a<2)+2*int(a==0))
        margin=min(full)*464-4*64*32-8*dim
        low.append(dict(output=a,full=full,dimension=dim,margin=margin))
    assert min(x['margin'] for x in low)==13696
    high=[]
    for a in range(4,8):
        for active,need in [(True,keep),(False,inactive)]:
            left=len(allowed(a))-len(need)
            dim=256*(2+int(not active))
            margin=left*4*464-4*64*32-8*dim
            high.append(dict(output=a,active=active,nonpivots=left,dimension=dim,margin=margin))
    assert min(x['margin'] for x in high)==6272
    assert 16*F(1,2**min(x['margin'] for x in low+high))*F(1001,1000)<F(1,2**6200)
    assert all(h>=120 for r in late-{109} for b in slots()[r] for h in [(16768+b*11)%256])
    assert all(2*t+1 in TAPS for t in range(16,60))
    assert F(2**32,q)**(44*2048)<F(1003,1000)
    used={(r*128+15808+i)//1024 for r in range(16,60) for i in range(128)}
    assert used==set(range(17,23))
    assert (15808+128*16)%1024==448 and (15808+128*60)%1024==960
    return dict(tail=lanes,opening_faces=loc,needed=sorted(keep),inactive=sorted(inactive),
                low=low,high=high,paths=[path(i) for i in range(3)])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
