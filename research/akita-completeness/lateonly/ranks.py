from fractions import Fraction as F
from math import comb
from orders import ROOT, LAYOUTS
from rankcost import anchors, late, interior
from slots import CUT, LATE, touched
from geometry import Q
from bounds import plane_bits, pair, plans


def positions():
    assert 66*256==16768+128 and 60*256+1024*11//8==16768
    assert {tuple(x for b in plans(i)[0] for x in pair(b,i)) for i in range(512)}==set(LAYOUTS)
    assert all(0<=x<60 for a in LAYOUTS for x in a)
    assert set(range(66,82))|set(range(93,109))<=set(LATE)
    assert 110-82==28 and 28*8==224
    assert 2*(2*128-1)+2*(2*64-1)==764
    assert 2*Q**1000>2**32000
    for a,cols in enumerate(CUT):
        used=[touched(x,cols) for x in LATE]
        assert len(set.union(*used))==sum(map(len,used))
        assert min(plane_bits(x,cols) for x in LATE)>=4677
        assert not (cols&set(range(64*a+14,64*a+53)))
    for deficit,missing in [(16,1),(33,2),(42,3)]:
        w=65+43-missing
        margin=256*missing*(4677-24*w)-deficit*32768-(16*comb(43,missing)).bit_length()
        print("Combined deficit cap, unpaid late rows per sign, margin",deficit,missing-1,margin)
        assert margin>7000
    assert 256*(4677-24*107)<17*32768
    return F(1,2**7000)


def late_duals():
    dim=98*2048
    for e in (511,2558):
        cases=[(1,dim//2+e,8),(1,dim+e,4),(2,dim+e,8)]
        margins=[((16*v-1)*2048-e-768)*31999//1000-b*p for v,p,b in cases]
        assert min(margins)>28000
        print("Late dual residual cost and margins",e,*margins)
    return F(1,2**28000)


def sole_dual(r,p,e):
    d=e+764
    m=(76+p)*1024
    entropy=(1024*r-d-256)*31999//1000
    return entropy-8*(m//2+d),entropy-4*(m+d)


def early_duals():
    for e,minimum in ((511,17),(2558,21)):
        margins=[sole_dual(r,min(120,2*r+10),e) for r in range(minimum,57)]
        assert min(min(x) for x in margins)>6000
        previous=minimum-1
        assert min(sole_dual(previous,2*previous+10,e))<0
        for x in range(55):
            for y in range(57):
                if x+y+10>=2*minimum+9:
                    assert max(x,y)>=minimum
        print("Sole early dual cost, band threshold, sufficient total, worst margins",
              e,minimum,2*minimum+9,*map(min,zip(*margins,strict=True)))
    return F(1,2**6000)


def lists():
    maximum=F(0)
    for k in (2,3):
        for charge,limit in ((5368,8*k-8),(7415,8*k-10)):
            assert charge in (511+255+2047+5*511,2558+255+2047+5*511)
            half=F(8*2**(charge+limit*1024),Q**(256*k-64))
            short=F(384*2**(charge+(limit+2)*1024),Q**(256*k-23))
            assert half<F(1,2**772) and short<F(1,2**31)
            assert half*2**1024>1 and short*2**1024>1
            assert Q*short>F(1,2**30)
            maximum=max(maximum,half,short)
            print("Products, scalar charge, direction limits for halves and windows",
                  k,charge,limit,limit+2)
    assert 8*2**(5368+14*1024)>Q**(512-64)
    return maximum


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    masks=F(4*24*9**64,2**256)
    assert masks<F(1,2**46)
    interior()
    loss=masks+positions()+anchors()+late()+late_duals()+early_duals()+lists()+F(1,2**121)
    assert F(1009,1000)*loss<F(1,2**31)
    assert (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")[5]=="73231"
    print("Mask exception below 2^-46. Combined selected exceptions below 2^-31. Proof 73231 bytes.")
