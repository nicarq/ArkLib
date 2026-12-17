"""Exact counts for the selected addresses, both CRT tests and the low-plane tail."""
from fractions import Fraction as F
from layout import BIG_T0, BIG_P, ROOT, Q, T_START, report
import json

def directions(row):
    lo,hi=[(1296,1536),(4096,4208)][row]
    used=[j for j in range(lo,hi) if j//16 not in BIG_P|BIG_T0]
    assert all(j//16>=32 and j//16<640 for j in used)
    assert {j//2400 for j in used}=={row}
    assert len({j//1024 for j in used})==1
    assert all(j//16<120 or j//16>=256 for j in used)
    z={j%2400-8*162 for j in used}
    assert all(0<=j<512 for j in z)
    a3={j%512 for j in used if j<4096}
    assert len({j//512 for j in used if j<4096})<=1
    assert z.isdisjoint(a3) and a3.isdisjoint(range(80,272))
    assert all(divmod(T_START+j%2400,512)==(9,j%2400-8*162) for j in used)
    assert len(used)==[128,96][row]
    earlier=512*(4*int(min(used)<3584)+int(min(used)<3520))
    free=len(used)*64-earlier-30*64-12*64*int(bool(a3))
    slack=4*free-64*32
    return dict(row=row,span=[lo,hi],big_indices=sorted({j//16 for j in used}),
                slots=len(used),Bpositions=sorted(z),A3positions=sorted(a3),
                earlier=earlier,free=free,slack=slack)

def low_tail(limit,exception):
    data=json.loads((ROOT/'rank/bounds.json').read_text())['bands'][f'1-{limit}']
    assert data['count']==1 and data['groups']==1 and data['sign_test']
    v=sum(F(1,2**b) for _,_,_,b in data['bands'])+F(1,2**data['bands'][-1][0])
    cut=data['ideal_bits_4096']
    early=F(1009,1000)
    total=early*(v*4096+F(1,2**exception))
    assert total*2**cut<1
    return dict(limit=limit,ideal_bits=cut,upper_millionths_of_limit=(total*2**cut*10**6).__ceil__())

def certify():
    out=report(27)
    assert len(out['groups'])==27 and sum(map(len,out["groups"].values()))==306
    assert len(out['cases'])==140 and out['margin']==15872
    assert pow(2**32,16384)<2*pow(Q,16384)
    assert 2*15**2<Q
    assert all(y['columns']*16<=16384 for y in out['cases'])
    w=[directions(j) for j in range(2)]
    assert [x['free'] for x in w]==[2944,4224]
    a2=sum(F(4,2**t['slack']) for t in out['cases'])
    b2=sum(F(4,2**t['slack']) for t in w)
    assert a2<2**10*F(1,2**15872) and b2<2**3*F(1,2**7680)
    u=7677
    assert (a2+b2)*2**u<1
    e=(9*u-6)//10
    assert e==6908 and 10*e<=9*u-6
    out.update(windows=w,uniform_exceptions_bits=u,ideal_before_early_bits=e,
               low_plane=[low_tail(c,e) for c in (16000000,15700000)])
    return out

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(certify(),indent=1))
