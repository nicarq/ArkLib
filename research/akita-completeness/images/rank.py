"""T3 rank increment on the smaller affine observation space."""
from pathlib import Path
import sys,json
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'placement'))
from layout import BIG_P,BIG_T0,slots,plane

def target(r):
    h=set(range(32*r,32*r+32))-BIG_P-BIG_T0-set(range(4))-set(range(120,128))
    assert all(x<264 for x in h)
    return h

def count(r,occupied):
    H=target(r)
    n=len(H)
    assert n>=12
    suffix=int(bool(H&set(range(128,195))))
    later=occupied if r>=4 else 0
    earlier=dict(F0=256*int(min(H)<32),F1=256*int(min(H)<16),D2=256*int(min(H)<30),
        B1=4*512*int(min(H)<224),D1=512*int(min(H)<220),A1=2048*int(r>=4),
        A2=30*128,other_T3=11*128)
    W=sum(earlier.values())
    T=2048*(later+suffix)
    one=4*(n*1024-T//2-W)-32*64
    both=4*(n*2048-T-W)-32*128
    return dict(A3=r,free_big=sorted(H),later=later,suffix=suffix,T=T,W=earlier,
        one=one,both=both,margin=min(one,both))

def occupied_per_window(blocks):
    result=[]
    for r in range(8):
        H=target(r)
        touched=set()
        for b in blocks:
            i,k=divmod(16768+11*b,256)
            if H.intersection(range(k,k+11)):touched.add(i)
        result.append(len(touched))
    return result

def report():
    eligible=slots()
    assert len(eligible)==27 and sum(map(len,eligible.values()))==306
    assert all(plane(i,d)==(9,8*(i-162)+d) for i in range(162,226) for d in range(8))
    assert not (target(0)&set(range(32,256)))
    assert all(not (target(r)&BIG_P) for r in range(8))
    caps=[max(n for n in range(28) if count(r,n)['margin']>=300) for r in range(8)]
    edge=min(count(r,n)["margin"] for r,n in enumerate(caps))
    assert edge==1536
    common=min(caps)
    rows=[count(r,common) for r in range(8)]
    example=[bs[-(j%2)] for j,bs in enumerate(eligible.values())]
    inventory=occupied_per_window(example)
    assert all(n<=k for n,k in zip(inventory,caps))
    assert sum(count(r,n)['margin']<300 for r,n in enumerate(inventory))==0
    return dict(prefix_raw_before=32*2048,prefix_raw_after=4*2048,
       saved_raw=(32-4-len(BIG_P.intersection(range(4,32))))*2048,
       added_constraints=3*256,edge=edge,position_caps=caps,common=common,cases=rows,
       margin=min(t['margin'] for t in rows),example_blocks=example,example_touched=inventory)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
