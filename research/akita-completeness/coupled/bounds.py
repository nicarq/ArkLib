from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from defect.bounds import Q, TRANSFER, linear_step, list_risk, tail

G=F(2**32,Q)
P=F(7,8)


def modes(w):
    k=max(0,10-w)
    yield "injective", min(F(1),F(64**w,Q))
    yield "opposite", min(F(1),G*P**k)
    yield "offset", min(F(1),2*G**2*F(13,16)**k)
    for a in range(2,8):
        yield f"height {a}", min(F(1),(2*a-1)*G*F(1+7//a,8)**k)


def rank_cube(r,k,cost):
    assert 1<=r<=8 and 1<=k<=69
    words=8*k
    lines=sum(Q**i for i in range(r))
    assert lines<=2**(32*(r-1))
    if r>=4:
        assert P**(5*r)<F(1,2**3)
        factor=2
    else:
        factor=256
    return (factor*lines)**3 * G**(6*words)*P**(30*words-5*(cost+255*r))


def report():
    assert Q==2**32-99 and 8**10==2**30
    assert 2*7*7<Q and 7<Q//2 and 128*8==1024
    for w in range(12):
        name,p=max(modes(w),key=lambda z:z[1])
        assert p**3<=G**6*P**(30-5*w)
        print("dimension",w,"worst",name,"cubed bound holds")
    assert max(v for _,v in modes(6))==1
    assert G**6*P**(30-4*6)<1
    assert all(649<= (88*s+11*c+j)//8<1408
               for s in range(59,128) for c in range(8) for j in range(11))
    for k,t,e in [(69,33,4),(69,2,256),(64,3,4),(66,15,4),(66,0,256)]:
        risk=rank_cube(8,k,8*t+e)
        if k==66 and e==256:
            assert risk>F(1,2**(3*89))
            print("66 positions and 256 constraints fail the estimate")
            continue
        assert risk<F(1,2**(3*96))
        print(k,"positions with t",t,"and opening dimension",e,"rank loss under 2^-96")
    assert rank_cube(8,64,8*4+4)>F(1,2**(3*96))
    assert rank_cube(8,63,4)>F(1,2**(3*96))
    assert rank_cube(8,66,8*16+4)>F(1,2**(3*96))
    assert rank_cube(8,69,8*3+256)>F(1,2**(3*96))
    assert rank_cube(8,69,8*34+4)>F(1,2**(3*96))
    assert rank_cube(8,69,4)<F(1,2**(3*182))
    for r in range(1,9):
        assert rank_cube(r,69,272)<F(1,2**(3*96))
    one=linear_step(1,8)
    assert 8*one<F(1,2**188)
    assert 8*max(linear_step(p,8) for p in (1,2,3))<F(1,2**124)
    print("eight rank-one steps under 2^-188, up to rank three under 2^-124")
    moment=tail(10,427000,207,95)
    for d,m in [(511,14),(2558,10)]:
        row=list_risk(1,m,d,2048,0)
        assert row<F(1,2**2051)
        risk=F(1,2**96)+F(1,2**128)+10*row
        assert TRANSFER*(moment+risk)<F(1,2**94)
        assert F(1,2**90)+TRANSFER*(moment+risk)<F(1,2**89)
    print("joint block 15 tail under 2^-94, 136-image tail under 2^-89")


if __name__=="__main__":
    report()
