from fractions import Fraction as F
from math import comb
import sys
from family import ROOT, STARTS, dependence
from slots import CUT, LATE, touched
from geometry import Q

sys.path.insert(0,str(ROOT/"partialrank"))
from bounds import anchors, plane_bits, test_rows, plans, pair, repair


def early():
    for start,targets in zip(STARTS,((2,3),(0,1)),strict=True):
        cols=[start+2*j for j in range(60)]
        assert all(set(cols)<=CUT[a]==repair(a) for a in targets)
        for x,j in enumerate(cols):
            c=43*x+start//6
            assert 256*x+j==6*c and j+5<256
            assert all(256*r+k<6*c for r in range(x+1) for k in cols[:x+1] if (r,k)!=(x,j))
    assert STARTS[1]>=32 and 51*1024*64<Q//2 and 2*7**2<Q
    risk=F(4*60*9**64,2**256)
    assert risk<F(1,2**45)
    print("Paired masks, maximum leading minors, union below",4*60,"2^-45")
    return risk


def late():
    panels=set()
    for pos in range(512):
        first,last=plans(pos)
        a=tuple(x for b in first for x in pair(b,pos))
        z=tuple(x for b in last for x in pair(b,pos))
        assert a==tuple(a[0]+4*i for i in range(14))
        assert len(z)==10 and set(z)<=set(range(68,109))
        panels.add((a,z))
    assert len(panels)==5 and {a[0] for a,z in panels}=={0,4,5,6,7}
    mixed=sum(comb(41,i) for i in range(1,7))
    test_rows("mixed",[range(68,109)],range(16,256),0,1,mixed,6)
    test_rows("middle",[z for a,z in panels],range(256),14,1,len(panels))
    test_rows("raw",[LATE],range(32,256),60,2,1)
    test_rows("unused",[LATE],range(224,256),0,32,1)
    return F(4,2**7000)


def pivots():
    low=-4*((8**10-1)//7)
    high=3*((8**10-1)//7)
    assert high-low+1==2**30 and -(2**30)<low<=0<=high<2**30
    for x,t in ((low,-1),(-1,-1),(0,-2),(high,-2)):
        assert x+(t-1)*2**30 < -2**31 <= x+t*2**30
        assert x+(t+3)*2**30 < 2**31 <= x+(t+4)*2**30
    for a,cols in enumerate(CUT):
        seen=[touched(x,cols) for x in LATE]
        assert len(set.union(*seen))==sum(map(len,seen))
        minimum=min(plane_bits(x,cols) for x in LATE)
        bottom=max(sum(plane_bits(x,[j])==24 for j in cols) for x in LATE)
        assert minimum>=4677 and bottom<=56
        print("Region, slots, minimum bits, maximum slots without top digit",a,len(cols),minimum,bottom)
    def margin(p,d,missing):
        width=43-missing+p
        before=256*missing*(4677-24*width)-d*32768
        ntop=256*missing*max(0,width-56)
        count=16*comb(43,missing)
        return before-count.bit_length(),before+3*ntop-(count*5**ntop).bit_length()

    for p in (41,42,43):
        before,after=margin(p,42,2)
        print("Early rank, old and new margins in bits",p,before,after)
        if p==42:
            assert before<0 and after>7000
        if p==43:
            assert after<0
    for p,d,missing in [(60,17,1),(60,35,2),(42,42,2),(60,42,3)]:
        bits=margin(p,d,missing)[1]
        assert bits>7000
        print("Rank cap, deficit cap, rows left unpaid per sign, margin",p,d,missing-1,bits)
    return F(1,2**7000)


def interior():
    interval=set(range(13,1013))
    reads=[set.union(*(touched(x,cols) for x in LATE)) for cols in CUT]
    assert all(region<=interval for region in reads)
    assert min(set.union(*reads))==13 and max(set.union(*reads))==1012
    print("Image counts by region",*map(len,reads))
    for k in range(1003,1025):
        certified=interval & set(range(k))
        if k<1005:
            a,b=dependence(k,k+1),dependence(k,k+2)
            assert (a[0],a.get(4,0),b[0],b[4])==(1,0,1,1)
            assert not {0,4}&interval
            certified.update((k+1,k+2))
        assert certified<=interval and len(certified)>=992
        assert max(2*len(region-certified) for region in reads)<=16
    print("All 22 ranks have at least 992 independent rows on [13,1013), combined deficit at most 16")


def compression():
    assert Q**1000>2**31999
    for offset,start in [(0,11),(27,38)]:
        assert {i+offset for i in range(11,27)}==set(range(start,start+16))
    assert {i+t for i in range(11,27) for t in (55,82)}<=set(LATE)
    for m,e in [(110*2048,511),(98*2048,2558)]:
        cases=((1,m//2+e,8),(1,m+e,4),(2,m+e,8))
        margins=[((16*v-1)*2048-e-768)*31999//1000-b*p for v,p,b in cases]
        print("Residual cost and dual margins",e,*margins)
        assert min(margins)>28000
    maximum=F(0)
    for cost,limit in [(5368,16),(7415,14)]:
        half=F(8*2**(cost+limit*1024),Q**704)
        window=F(384*2**(cost+(limit+2)*1024),Q**(768-23))
        assert half<F(1,2**772) and window<F(1,2**31)
        assert half*2**1024>1 and window*2**1024>1
        assert window*Q>F(1,2**30)
        print("Cost, unpaid field directions for halves, for windows",cost,limit,limit+2)
        maximum=max(maximum,half,window)
    return F(3,2**28000)+maximum


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    interior()
    loss=early()+anchors()+late()+pivots()+compression()+F(1,2**121)
    assert F(1009,1000)*loss<F(1,2**31)
    assert (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")[5]=="73231"
    print("Restored loss below 2^-31, unchanged 73231 bytes")
