"""Local exposure sets on the root whose first 640 images disclose A2."""
import json
from fractions import Fraction as F
from bounds import C,D,Q,energy,bits,transfer

def setup_indices(j):
    return {x//11 for x in range(256*j-16768,256*(j+1)-16768) if 0<=x<640*11}


def local_indices(b):
    return range(8*b-124,8*b-115)


def check(b):
    rows=list(local_indices(b))
    assert b in range(23,29)
    assert set(rows)=={(b*1024+j-15808)//128 for j in range(1024)}
    early=[j for j in rows if j<65]
    late=[j for j in rows if setup_indices(j)]
    assert not set(early).intersection(late)
    assert all(j<=108 for j in rows)
    exposed=set().union(*(setup_indices(j) for j in rows))
    if not late:
        assert b==28 and not early
        return dict(block=b,zero=True)
    free=set(range(256))-exposed
    available=[]
    for j in late:
        cols=[i for i in free if 2<=i<254 and 0<=256*j+i-16768<640*11]
        assert len(cols)>len(rows)-1
        for i in cols:
            x=8*(256*j+i-16768)
            lo=8*(256*j-16768)
            assert x//11*11>=lo and ((x+7)//11+1)*11<=lo+8*256
        available.append(len(cols))
    locked=[]
    counts=[]
    residual=[]
    for r in range(10):
        unlocked={i for i in range(1024) if r*64+i//16 not in exposed}
        if not unlocked:
            locked.append(r)
            continue
        eligible={i for i in unlocked if (b*1024+i-15808)//128 in late}
        assert eligible
        assert all({16*(i//16)+k for k in range(16)}<=eligible for i in eligible)
        total=len(eligible)
        counts.append(total)
        residual.append(32*16*total-11*D*(len(early)+len(late))-64*32)
    assert min(residual)>=8192
    assert (not early or (b==23 and locked==[0]))
    return dict(block=b,root_window=[min(exposed),max(exposed)+1],
                fixed_early=early,mixed=late,available_pivots=min(available),
                frozen_A2_rows=locked,min_fresh_columns=min(counts),rank_margin=min(residual))


def report():
    assert C**512<2 and C**(1024*16)<2
    assert F(8**8, Q)**256<F(1,2**2047)
    assert F(2**9, Q)**512<F(1,2**11775)
    assert 2*64**2<Q and 128**4<Q//2
    assert [i for i in range(640) if divmod(i,5)[0]>=512]==[]
    out=[check(b) for b in range(23,29)]
    assert (90*F(1,2**5631)+100*F(1,2**8191)+5*F(1,2**19450)
            +5*F(1,Q**1024))<F(1,2**5600)
    stats=energy()
    p=F(1009,1000)*(109*F(1,2**218)+8*F(1,2**247)+F(8,2**336)
        +109*F(1,2**5000)+12*F(1,2**223)+7*F(1,2**19450)+F(1,2**5600))
    assert bits(p)>=211
    return dict(blocks=out,uniform_joint_bits=bits(p),ideal_joint_bits=transfer(bits(p)),
                T2_thirteen=12*stats['T2_per_window'],zero_block=28)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=2))
