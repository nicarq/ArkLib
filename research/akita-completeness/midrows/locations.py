"""Shared setup in 2048-scalar slots. Column indices within a row are zero based."""
from pathlib import Path
from itertools import permutations,product
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'placement'))
from layout import slots,BIG_P,BIG_T0,SLICES
ROWS=(0,3,5)
OPEN=set(range(86,97))
TAPS=set(range(33,120,2))
def fold_rows(h):
    return tuple(s+h//8 for s in SLICES[:-1])
def allowed(a):
    return sorted(set(range(32*a,32*a+32))-BIG_T0-BIG_P-set(range(4))-set(range(120,128)))
def path(offset):
    full=list(range(offset,14,3))
    for order in permutations(full,4):
        known=set(range(16))
        for k in order:known.difference_update(range(k,k+3))
        for k in order:
            if k^8 not in known:break
            known.update(range(k,k+3))
        else:return order
    raise AssertionError(offset)

def report():
    late=set(slots())|{109}
    assert SLICES==(0,27,55,82,110)
    j={r:{i//3 for i in range(512*r,512*r+512)} for r in range(6)}
    assert j[3]==set(range(512,683))
    assert 432+32*1024//128==688 and j[3]<=set(range(432,688))
    assert all(j[a].isdisjoint(j[b]) for a,b in permutations(ROWS,2))
    J=set.union(*(j[r] for r in ROWS))
    keep={r for r in late if {(15808+128*r+k)%1024 for k in range(128)}&J}
    case0=(keep|{r for r in late if r>=82})-OPEN
    assert len(keep)==19 and len(case0)==17
    assert TAPS.isdisjoint(BIG_P|BIG_T0)
    assert {fold_rows(h)[3] for h in TAPS}==OPEN
    assert {fold_rows(h)[3] for h in range(72,89,2)}<=OPEN
    assert {fold_rows(h)[2] for h in TAPS}&(set(range(4,60))|late)=={59}
    sets=[sorted(TAPS&set(range(40,64))),sorted(TAPS&set(range(64,120)))]
    for taps in sets:
        assert len(taps)>=12
        blocks=[{fold_rows(h)[s] for h in taps} for s in range(4)]
        assert blocks[0]|blocks[1]<=set(range(4,60))
        assert not blocks[2]&(set(range(4,60))|late)
    assert sum(fold_rows(h)[2]==59 for h in TAPS)==4
    assert min(sum(fold_rows(h)[3]==r for h in TAPS) for r in OPEN)==4
    assert min(11-len(set(range((16768+11*b)%256,(16768+11*b)%256+11))&BIG_T0)
               for v in slots().values() for b in v)>=10
    assert all(h//8+55 not in late for h in range(120))
    q=2**32-99
    for n in (128,256,2048):
        assert pow(q,n//2,n*2)==1 and pow(q,n//4,n*2)!=1
    assert q>2**31 and 2*30**2<q
    low=[]
    for a in range(4):
        taps=allowed(a)
        totals=[sum(sum((512*r+16*(h%32)+k)%3==0 for k in range(14)) for h in taps) for r in ROWS]
        cost=32*(3*64+256*(1+int(a==0)+int(a<2)))
        low.append(dict(a=a,full=totals,taps=len(taps),cost=cost,margin=min(totals)*464-cost))
    assert min(r['margin'] for r in low)==3616
    high=[]
    for a in range(4,8):
        for masked,k in [(True,len(keep)),(False,len(case0))]:
            count=len(allowed(a))-k
            cost=32*(3*128+(0 if masked else 256))
            high.append(dict(a=a,masked=masked,remaining=count,cost=cost,margin=4*count*464-cost))
    assert min(r['margin'] for r in high)>=5504
    return dict(included=ROWS,needed=sorted(keep),unmasked=sorted(case0),active_mask=sorted(OPEN&late),
                active_choices=sum(len(slots()[r]) for r in OPEN&late),
                lower_reserves=sets,low=low,high=high,paths=[path(i) for i in range(3)])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
