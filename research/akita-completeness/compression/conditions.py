"""Dimension, setup exposure and arithmetic certificates for the compression argument."""
from fractions import Fraction as F
import json
from geometry import ROOT,Q,WINDOWS,geometry,after_A2,old_reads
from reconstruct import read_case
import sys
sys.path[:0]=[str(ROOT/'selection')]
import tail
from history import digits

CAP=24200000
UNIT=F(1,2**256)


def root_exposure():
    r,=[v['schedule'] for v in json.loads((ROOT/'witness/input/fp32_dense.aks').read_text())['rows']
        if v['schedule']['root']['input_witness_len']==2**30]
    g,=r['root']['params']['groups']['entries']
    p=g['profile']
    assert p['inner']['digits']==dict(log_basis=7,num_digits=5)
    assert p['blocks']['live_blocks']==1024
    a=p['inner']['matrix']
    assert (a['input_width'],a['output_rank'])==(2560,1)
    assert a['security_route']['Linf']['ring_dimension']==2048
    revealed=set()
    for b in range(640):
        pos,i=divmod(b,5)
        assert pos<512
        val=128**i
        assert val<Q//2
        assert digits(val,5,128)==[int(i==k) for k in range(5)]
        revealed.update(range(16*b,16*b+16))
    assert revealed==set(range(10*1024))
    assert 4800*128==300*2048
    return dict(root_entries=640, exposed_128_chunks=len(revealed),
                first_blocks_covering_B2=300, remaining_A2_rank=0)


def example():
    # A prescribed intermediate input, without a claim of reachability from L0.
    primary=[next(j for j in range(1024) if 290+11*i<=3*j-512*i<293+11*i)
             for i in range(6)]
    extra=[j for j in range(201,225)]
    active=primary+extra
    assert len(set(active))==30 and active[-1]<840
    assert all(3*j//512 in range(6) for j in active)
    out=[{3*j%512 for j in active if 3*j//512==i} for i in range(6)]
    first={j for j in range(64)}
    locked=first|{j+1024*r for r in range(10) for j in active}
    assert len(locked)==64+300
    assert all(j>=64 for j in active)
    fixed_seven=[]
    for i in range(8):
        available={j for j in range(272,512) if 512*i+j not in locked}
        pivots=[]
        for k in range(6):
            col,=sorted(out[k].intersection(available).difference(
                set().union(*(x for b,x in enumerate(out) if b!=k))))[:1]
            pivots.append(col)
        zero=available.difference(set().union(*out))
        assert zero and len(available)>=12
        assert set(pivots).issubset(available)
        fixed_seven.append([len(available),pivots,min(zero)])
    assert all(sum(512*r+j not in locked for j in range(80,144))>=4 for r in range(8))
    assert all(sum(512*r+j not in locked for j in range(a,b))>=13 for _,r,a,b in WINDOWS)
    assert all(set(out[i]).isdisjoint({0}) for i in range(6))
    return dict(S2_impulses=active, A2_free_polynomials=300, Z2_positions=[sorted(p) for p in out],
                dimensions_and_pivots=fixed_seven,scope="intermediate input only")


def reference():
    assert 16**64==2**256
    assert (F(2**32,Q)**32768)<2 and (F(2**32,Q)**38400)<2 and F(2**32,Q)**256<2
    assert all((b-a-30)>=13 for _,_,a,b in WINDOWS)
    assert 240-30>=12 and 64-30>=4
    b_fail=4*2*UNIT
    other=16*2*UNIT
    new=16*5*2*UNIT
    assert b_fail+other+new < F(1,2**248)
    assert b_fail==F(1,2**253)
    prev=tail.compute()['low_and_T']
    assert prev['uniform_bits_after_nonce']==206
    assert F(1,2**206)+b_fail+other+new < F(1,2**205)
    assert tail.transfer(205)==179
    assert F(1,2**179)+F(971,1000)**4096<F(1,2**170)
    return dict(B_uniform_exception_bits=253, all_rank_exceptions_bits=248,
                new_joint_uniform_bits=205, iid_after_transfer_bits=179,
                joint_L4_exhaustion_bits=170)


def row_bound(case):
    _,src,_,_,pivots=read_case(case)
    active=[i for i,v in enumerate(src) if any(v)]
    blocked=after_A2()|set(range(64))
    lost=[]
    for b in range(12):
        for r in range(8):
            if not any(j//512==b and (512*r+j%512) not in blocked for j in active):
                lost.append((b,r))
    assert len(lost)==(1 if case else 2)
    assert all(k not in blocked and (k>=4096 or k%512 not in set(range(80,272))|
               {i%512 for i in active}) for row in pivots for k in row)
    upper=1216512 if case else 12*114688
    cost=13440000+len(lost)*128*3072+96*224*260+upper+49152
    assert cost<CAP
    return dict(lost_outputs=lost, pre_exposed_chunks=len(blocked),total_upper=cost)


def sparse():
    total=lambda k:13440000+256*3072+96*224*260+k*114688+49152
    assert total(37)<=CAP<total(38)
    assert 12*F(1,2**219)<F(1,2**215)
    assert tail.transfer(215)>=175
    return dict(nonzero_pre_suffix_entries=37,free_binary_polynomials=96,
                total_upper=total(37), next_count=total(38),joint_exhaustion_bits=170)


def family_mass():
    count=8**256
    uniform=F(count,Q**256)
    ideal=count*(F(1,Q)+F(Q,2**64))**256
    assert F(1,2**7424)<uniform<F(1,2**7423)
    assert F(1,2**7168)<ideal<F(1,2**7167)
    return dict(family_log2=768,uniform_upper_bits=7423,ideal_upper_bits=7167)


def compute():
    assert 7*2**21+2<Q
    assert (2**3)**256==2**768
    assert F(98168,100000)**4096 > F(1,2**110)
    return dict(geometry=geometry(),rank_cost=reference(),family_mass=family_mass(),sparse=sparse(),
                original=row_bound(False), dependent=row_bound(True),
                root_obstruction=root_exposure(),example=example())


if __name__=='__main__':
    if not __debug__: raise RuntimeError("assertions required")
    print(json.dumps(compute(),indent=2))
