from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from defect.bounds import Q, TRANSFER, list_risk, tail


def grouped(g,m):
    atom=F(5,2**33)
    grid=F(2**32,Q)**2048
    return grid*(Q**(128*g)*atom**(256*m)+(2*Q**64)**g*atom**(128*m))


def report():
    assert Q==2**32-99 and TRANSFER<=F(1009,1000)
    standalone=grouped(1,1)
    first=grouped(8,5)
    dense=list_risk(1,0,511,256,0)
    assert dense==F(Q**128*16**511+2*Q**64*256**511,Q**256)
    assert 0<dense<F(1,2**2051)
    assert 0<standalone<F(1,2**1877)
    assert 0<first<F(1,2**3241)
    assert grouped(10,5)>1 and grouped(8,4)>1
    print("per target under 2^-1877 alone, 2^-3241 for eight rows, 2^-2051 for occupied columns")
    print("enumerating all ten rows or using only four full chunks gives more than one")
    assert 2*15**2<Q
    assert (1850263372*2359648329-1393331260*2396761717)%Q==2288215064
    pivot=F(2**32,Q)**2048*F(4,16**128)
    assert F(1,2**510)<pivot<F(1,2**509)
    print("two roots on each of two factors, pivot failure under 2^-509")
    moment=tail(10,427000,207,95)
    anchor=F(1,2**128)
    assert 0<moment<=F(1,2**95)
    for name,price in (("outside",anchor+10*standalone),
                       ("joint",anchor+8*first+2*standalone),
                       ("occupied",anchor+10*dense),
                       ("two anchors",2*anchor+pivot+8*first)):
        assert 0<TRANSFER*price<F(1,2**126)
        assert TRANSFER*(moment+price)<F(1,2**94)
        assert F(1,2**90)+TRANSFER*(moment+price)<F(1,2**89)
        print(name,"joint tail under 2^-94 for block 15 and 2^-89 for 136 images")


if __name__=="__main__":
    report()
