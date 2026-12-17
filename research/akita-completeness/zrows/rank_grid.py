"""Restriction of the shared tape to two response rows, in R2048 units."""
from pathlib import Path
import json,sys
from fractions import Fraction as F
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'placement'))
from layout import BIG_P,BIG_T0,slots
q=2**32-99
EDGE=(0,5)
def sites(r,start,width):
    return [(512*r+c)//3 for c in range(start,start+width-2) if (512*r+c)%3==0]

def report():
    J={u//3 for u in range(3072) if u//512 in EDGE}
    assert J==set(range(171))|set(range(853,1024))
    assert not J.intersection(range(192,840))
    late=sorted(set(slots())|{109})
    keep=[r for r in late if any((15808+128*r+i)%1024 in J for i in range(128))]
    assert len(keep)==12 and len(late)==28
    used=sorted({(20*1024+j-15808)//128 for j in range(1024)})
    assert used==list(range(36,45))
    assert set(2*r for r in used).isdisjoint(BIG_T0|set(range(32))|set(range(120,256)))
    assert all(11*(b%128)>=264 for v in slots().values() for b in v)
    assert 20*1024-15808==36*128+64
    assert F(2**32,q)**(64*256)<F(1001,1000)
    assert 30*31*16<q//2 and 2*30**2<q
    assert pow(q,1024,4096)==1 and pow(q,512,4096)!=1
    assert pow(q,64,256)==1 and pow(q,32,256)!=1
    assert pow(983270775,2,q)==q-1
    for r in EDGE:
        for width in (8,16):
            groups=[sites(r,c,width) for c in range(0,512,width)]
            assert min(map(len,groups))>=(width-2)//3
            assert sum(map(len,groups))==len(set().union(*groups))
    rows=[]
    for a in range(8):
        allowed=set(range(32*a,32*a+32))-BIG_P-BIG_T0-set(range(4))-set(range(120,128))
        pivots=2*len(keep) if a>=4 else 0
        f0=256 if a==0 else 0
        count=min(len(sites(r,16*(h%32),16)) for h in allowed for r in EDGE)
        assert count>=4
        n=(len(allowed)-pivots)*count
        saving=n*(128*4-48)-32*(256+f0)
        rows.append(dict(output=a,slots=len(allowed),pivot_cap=pivots,
                         full_triples_per_slot=count,sites=n,exception_bits=saving))
    assert [x['slots'] for x in rows]==[16,16,16,12,32,31,31,32]
    margin=min(x['exception_bits'] for x in rows)
    assert margin>=4800
    return dict(columns=len(J),T1_required=keep,source_rows=used,rows=rows,
                rank_failure_bits=margin-4)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
