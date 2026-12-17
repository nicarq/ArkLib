"""Fixed assignments, tape positions and marginal T2 image windows."""
from pathlib import Path
from collections import Counter
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'placement'))
from layout import slots, BIG_T0 as I, BIG_P as P
ACTIVE=(327,492,703,891,1010,359)
SITES=(12,32,54,76,96,118,141,166,182,203,230,246)
def report():
    slots()
    assert not (I&P)
    assert all(256<=b<1024 and b%128>=60 for b in ACTIVE)
    pos={b:divmod(16768+11*b,256) for b in ACTIVE}
    assert all(120<=c<=245 for row,c in pos.values())
    assert min(11*(b%128) for b in ACTIVE)>=640
    assignment={r:ACTIVE[(r-4)%len(ACTIVE)] for r in range(4,60)}
    assert {v for r,v in assignment.items() if 43*r>=640}==set(ACTIVE)
    assert set(b for b in ACTIVE)==set(assignment.values())
    for i,j in enumerate(SITES):
        assert 48*j>=1024*i+512 and 48*(j+1)<=1024*(i+1)
        loc=3*j-64*i
        assert all(set(range(64*r+loc,64*r+loc+3)).isdisjoint(I) for r in range(10))
        if i<6:assert j in P
        else:assert any(c<=j<c+11 for _,c in pos.values())
    assert all((1024*i+1023)//48<128 for i in range(6))
    assert {80,79,86,95,103,108}=={h for h,c in pos.values()}
    assert 12288+80*32==14*1024+512
    assert all(set(range(64*r+32,64*r+34)).isdisjoint(I) for r in range(10))
    assert 15808+128*4==15*1024+960
    assert all(set(range(64*r+60,64*r+64)).isdisjoint(I) for r in range(10))
    assert 15808+128*108+64==29*1024
    for r in range(4,10):
        assert len(set(range(64*r,64*r+4))-I)>=3
    for b,h in enumerate((79,86,95,103),25):
        assert b*1024<=15808+h*128<=1024*(b+1)-128
    t=Counter((1024*b+j-15808)//128 for b in range(16,23) for j in range(1024))
    assert t==Counter({r:(64 if r in [4,60] else 128) for r in range(4,61)})
    assert 15808+128*60==22*1024+960
    assert 60*256+255<16768
    core={b:list(range(10)) for b in [*range(6),12,13,*range(16,23)]}
    core[15]=list(range(4))
    rich={b:list(range(10)) for b in [*range(23),*range(25,29)]}
    rich[29]=list(range(4,10))
    assert sum(map(len,core.values()))==154 and sum(map(len,rich.values()))==276
    return dict(assignment=assignment,segments=pos,response=SITES,core=core,rich=rich)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=1))
