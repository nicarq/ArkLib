from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
Q = 2**32-99
AUX = {77,78,79}
ANCHORS = (862,864,959,961)


def slots(w):
    return {divmod(256*r+j-16768,11) for r in range(66,109) for j in range(256-w,256)}


def representatives():
    assert len(slots(108))==43*108
    assert len({i for i,u in slots(108)})==461
    assert all(0<=i<1024 for i,u in slots(256))
    assert 66*256-16768==128
    for u in range(11):
        planes=[divmod(8*u+t,11) for t in range(8)]
        assert len(set(planes))==8 and all(0<=g<8 for g,d in planes)
    assert {8*u+t for u in range(11) for t in range(8)}==set(range(88))
    assert 2*7**2<Q
    cost = 2*(43+32)*F(8**10,Q)**256
    assert cost < F(1,2**504)
    print("Consecutive window, distinct image indices, total degree per sign",108,461,75)
    return cost


def periods():
    good = []
    for p in range(1,70):
        n = 11*p
        g = gcd(n,256)
        for s in range(59):
            t = 59+(s+p-59%p)%p
            assert 59<=t<128 and s%p==t%p
            assert 11*t>=649 and 11*t+10<1408
            assert all((128*b+s)%p==(128*b+t)%p for b in range(8))
        for base,width in [(65,256),(9,52),(65,108)]:
            if min(n,width)-base<=42*g:
                continue
            assert n//g>=43
            assert len({(256*j)%n for j in range(43)})==43
            if base==65 and width==256:
                good.append(p)
        if p<=11:
            assert (min(n,52)-9>42*g)==(p in (5,7,9,11))
        for r in range(66,109):
            for j in range(256):
                i,u = divmod(256*r+j-16768,11)
                assert 11*(i%p)+u==(128+(r-66)*256+j)%n
    assert good == [p for p in range(11,70) if p%2 or (p%4==2 and p>=14)
                                         or (p%8==4 and p>=28)]
    assert 43+65==108 and 43+9==52 and 108<=11*11
    print("Qualifying periods for unrestricted columns",len(good),*good)
    print("Short window periods up to eleven with initial rank at most nine",5,7,9,11)


def b0():
    assert max(AUX)<128 and min(AUX)>=59
    all_aux = {128*b+s for b in range(8) for s in AUX}
    assert len(all_aux)==24
    rate = F(Q**16,8**240)
    assert 99*2*24*2048<2**32 and 2*rate/(1-rate) < F(1,2**206)
    assert Q**16>8**160
    print("Auxiliary residues, independent images, upper loss exponent",sorted(AUX),len(all_aux),-206)
    sizes = []
    for b,i in enumerate(ANCHORS,6):
        row,j=divmod(16768+11*i,256)
        ks=[k for k in range(j,min(256,j+11)) if 32<=3*k-64*b<63]
        assert row<109 and len(ks)>=10
        for a in range(10):
            addresses=set(range(64*a+32,64*a+64))
            images={128*v+u//11 for u in addresses for v in range(8)}
            assert all({64*a+3*k-64*b,64*a+3*k-64*b+1}<=addresses for k in ks)
            assert not images&all_aux and i not in images|all_aux
            sizes.append(len(images|all_aux|{i}))
        print("Block, anchor, row, first, last, count",b,i,row,min(ks),max(ks),len(ks))
    assert max(sizes)==57 and len(sizes)==40
    d=2558
    size=Q**128*16**d+2*Q**64*256**d
    hit = F(size**2*8**(256*(88-80)),Q**2048)
    assert hit<F(1,2**14365)
    assert (1<<130)**2*hit<1
    assert Q**1024>(6*size+1)*2**9999
    print("Maximum rows for one comparison",max(sizes),"two-mask collision below 2^-14365")
    return F(1,2**206)+40*(F(1,2**129)+F(1,2**130))+F(1,2**9999)


def quotient():
    cols=set(range(224,256))
    seen=set()
    minimum=32*24
    for r in range(66,109):
        positions=[divmod(256*r+j-16768,11) for j in cols]
        images={i for i,u in positions}
        assert not seen&images
        seen.update(images)
        units=sum(2 if (8*u+t)%11==10 else 3 for _,u in positions for t in range(8))
        minimum=min(minimum,units)
    assert minimum==744
    late=24*256*(minimum-24*19)-32768*42
    assert late-(4*comb(43,24)).bit_length()>390000
    print("Previous inputs. Unused gain 20, margin",late-(4*comb(43,24)).bit_length())
    cut=set(range(129,141))|{151,152}|set(range(184,195))
    for omit,rank in [(1,20),(2,32)]:
        gaps=[]
        for a in range(4):
            active=set(range(16,216))-cut-set(range(64*a,64*a+53))
            lost=[len(set(range(8*i,8*i+8))&active) for i in range(27)]
            worst=max(sum(sub) for sub in combinations(lost,omit))
            assert worst==8*omit
            w=110-(rank if a<3 else 0)
            gaps.append(len(active)-worst-w)
        assert min(gaps)==(24 if omit==1 else 28)
        print("Omissions, unused rank, four minimum gaps",omit,rank,*gaps)
    p=2047+511+255+2047+511+3*511
    assert p==6904
    margin=min(4*(8*24*r-p)-64*r for r in range(40,257))
    assert margin==544
    cost=F(8,2**margin)/(1-F(1,2**704))
    assert cost<F(1,2**540) and 128+3*39-255==-10
    tv = F(1,2*Q**5)
    assert tv < F(1,2**160)
    print("Full output. Hankel rank cap 39, margin",margin,"one variation below 2^-160")
    return cost+4*tv


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    periods()
    loss=representatives()+b0()+quotient()+F(57,2**128)+F(1,2**121)
    assert F(1009,1000)*loss < F(1,2**119)
    assert F(1,2**119)+F(1,2**118)<F(1,2**30)
    assert (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")[5]=="73231"
    print("Unsigned comparison costs after selection below 2^-119. Proof 73231 bytes.")
