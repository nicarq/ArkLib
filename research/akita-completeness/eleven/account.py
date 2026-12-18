from fractions import Fraction as F
from pathlib import Path
from math import gcd

Q=2**32-99
ARCHIVE=Path(__file__).resolve().parents[1]


def modes():
    assert pow(Q,5,11)==1 and all(pow(Q,i,11)!=1 for i in range(1,5))
    assert gcd(5,1024)==1 and Q**4%16==1
    assert 88**2*7**2<=80*4744 and 4744**40<Q**20
    assert 2*14**2<Q
    tail=sum(8**i for i in range(10))
    assert 3*8**10-4*tail>Q//2
    assert -3*8**10+3*tail<-(Q//2)
    cost=16*F(5**8*2**8,Q)**256
    assert cost<F(1,2**1384)
    print("All sixteen orbits. Missing-mode probability below 2^-1384.")
    return cost


def margin(r,late,unused):
    observation=512*(r+36-2*unused)
    cost=2047 if late else 2047+764
    dim=20480 if late else 1024*(r-12)-27*2048
    pivots=observation+cost+(8192 if late else 0)
    return (dim-cost-512)*31999-1000*(1+8*pivots)


def support_costs(r,late):
    stable=1024*(r+32)
    loss=2047 if late else 2811
    raw=20480 if late else 1024*(r-12)
    base=(raw-loss-512)*31999-1000
    counts=[]
    for left in range(4):
        for right in range(4):
            active=left|right
            if not active:
                continue
            if late:
                expense=8*(stable//2+loss+8192) if active<3 else 4*(stable+loss+16384)
                discarded=0
            elif active<3:
                expense=8*(stable//2+loss)
                discarded=27*2048
            elif left==3 or right==3:
                expense=4*(stable+loss)
                discarded=27*2048
            else:
                expense=8*(stable+loss)
                discarded=0
            counts.append(base-1000*expense-discarded*31999)
    assert min(counts)==margin(r,late,2)
    return len(counts)


def compression():
    works=[]
    for late in (True,False):
        good=[r for r in range(121) if margin(r,late,2)>1000*500]
        works.append(set(good))
        print("Late pair" if late else "Early pair",min(good),max(good),"margin over 500")
    assert works[0]|works[1]==set(range(121))
    assert works[0]&works[1]=={85,86,87}
    boundary=min((margin(r,r<=84,2),r) for r in range(121))
    assert boundary[0]>14518*1000
    assert Q**1000>2**31999
    assert max(margin(85,late,0) for late in (False,True))<0
    assert all(margin(r,r<=84,2)>14518*1000 for r in range(121))
    print("Joint dual support checks",sum(support_costs(r,r<=84) for r in range(121)))
    print("Cut after rank sum 84. Worst margin per thousand, rank",*boundary)
    print("Without unused directions both bounds fail at 85.")
    return F(1,2**14518)


def projections():
    terms=[]
    for e,h,n,k in [(0,0,128,4),(0,2,64,8),(2047,1,64,8),(0,3,23,384),(2047,2,23,384)]:
        scalar=e+255+2047+5*511
        both=scalar+2048*(2+h)
        single=scalar+1024*(2+h)
        f=F(k*2**both,Q**(512-n))
        if n==128:
            f+=F(2*k*4**single,Q**448)
        assert f<F(1,2**520)
        terms.append(f)
        print("Earlier cost, extra rows lost per field, width, guaranteed bits",
              e,h,n,(f.denominator//f.numerator).bit_length()-1)
    assert F(384*2**(4857+2048*6),Q**489)>1
    assert F(8*2**(4857+2048*5),Q**448)>1
    return max(terms)


def ceilings():
    for width,name in ((128,"localspan/ceilings.log"),(64,"pairedlaw/profiles.log"),
                       (23,"pairedlaw/profiles.log")):
        records={}
        for row in (ARCHIVE/name).read_text().splitlines():
            if row.startswith("Width, initial, missing, choices, min/max ppm, within 1 percent"):
                bits=list(map(int,row.split()[-7:]))
                if bits[0:2]==[width,57]:
                    records[bits[2]]=bits[5]
        line=[records[i] for i in range(3)]
        print("Width and ppm with zero, one or two unmarked",width,*line)
        assert line=={128:[8998,9232,9567],64:[9116,9353,9691],23:[9577,9823,10173]}[width]


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    earlier=F(1,2**119)
    marked=F(57,2**128)
    symbolic=88*F(Q-819986333,Q)**256
    assert symbolic<F(1,2**71)
    cost=modes()+compression()+projections()+symbolic+marked
    assert earlier+F(1009,1000)*cost<F(1,2**70)<F(1,2**30)
    print("Comparison costs fit the existing 2^-30 reserve.")
    ceilings()
    assert (ARCHIVE/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")[5]=="73231"
    print("Unchanged proof size 73231 bytes.")
