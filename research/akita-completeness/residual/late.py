from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from defect.bounds import Q, TRANSFER, list_risk, tail


def test_shift():
    for q in [3,5]:
        good=bad=ref=total=leak=0
        for i,j,k in product(range(q),repeat=3):
            observation=(i+j+k)%q
            value=(observation*k)%q
            known=(observation+i)%q
            if observation:
                good+=value==known
                ref+=sum(z==known for z in range(q))
                leak+=sum(z==observation*k%q for z in range(q))
                total+=1
                for shift in range(q):
                    v=pow(observation,-1,q)*shift%q
                    assert (i+(j-v)+(k+v))%q==observation
                    assert (observation*(k+v))%q==(value+shift)%q
            else:
                bad+=value==known
        assert q*good==ref and q*total>leak and bad
    print("two finite replacements matched on good inputs, retaining the changed slot breaks replacement")


def report():
    active=[128*b+s for b in range(8) for s in range(94,128)]
    assert len(set(active))==272 and max(active)==1023
    pieces=[88*s+11*c+d for s in range(94,128) for c in range(8) for d in range(10)]
    assert len(set(pieces))==2720 and min(pieces)//8==1034 and max(pieces)//8==1407
    assert all(8*(j//88)+(j%88)//11==j//11 and j%11<10 for j in pieces)
    assert divmod(96*256-16768,11)==(709,9)
    assert (109*256+127-16768)//11==1023
    assert {a+b for a in [0,255] for b in range(256)}==set(range(511))
    assert (Q+8**10-1)//8**10==4
    assert all((i+64*a)//64==a for a in range(10) for i in range(36,44))
    print("272 independent images, 2720 ten-plane pieces, big addresses 1034 through 1407")
    print("first necessary root row 709 at digit 9, last 1023, ordinary degree range 0 through 510")
    density=1/(1-(272*2048)*F(2**32-Q,2**32))
    assert 1<density<F(1014,1000)
    moment=tail(10,427000,207,95)
    for name,t,e,c,m in [("scalar",77,4,511,14),("polynomial",46,256,2558,10)]:
        d=8*t+e
        spare=2720-d-2047
        rank=density*F(2048,8**spare)
        assert 0<rank<F(1,2**135)
        assert density*F(2048,8**(spare-8))>F(1,2**128)
        projection=list_risk(1,m,c,2048,0)
        assert 0<projection<F(1,2**2051)
        assert list_risk(1,m+1,c,2048,0)>1
        cost=rank+F(1,2**128)+10*projection
        assert TRANSFER*cost<F(1,2**127)
        assert TRANSFER*(moment+cost)<F(1,2**94)
        assert F(1,2**90)+TRANSFER*(moment+cost)<F(1,2**89)
        print(name,"dimension charge",d,"last codimension",spare,
              "rank failure under 2^-135, joint 136-image tail under 2^-89")
    assert 709>640 and 1025%Q!=0
    assert all(2*(16+5*(a<4))>22 for a in range(10))
    assert 511+2047==2558
    print("diagonal control fails the original ten row tests and meets all ten new tests")
    test_shift()


if __name__=="__main__":
    report()
