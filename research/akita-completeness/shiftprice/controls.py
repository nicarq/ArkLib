from decimal import Decimal as D, getcontext, ROUND_CEILING
from itertools import product
from math import comb, ceil
from collections import Counter

getcontext().prec=45
getcontext().rounding=ROUND_CEILING


def layouts():
    for period in (1,2,4,8):
        cells=Counter()
        for row in range(1024):
            if row%period not in {x%period for x in (862,864,959,961)}:
                continue
            for group,digit in product(range(8),range(10)):
                native=16768*8+row*88+11*group+digit
                block,slot=divmod(native//8,256)
                if 66<=block<=108:
                    cells[block,slot]+=1
        assert min(sum(cells[b,j]==8 for b in range(66,109)) for j in range(256))==(
            3 if period==8 else 11)
    assert sum(comb(31,i)*comb(10,j) for i in range(8) for j in range(4) if i+2*j<=7)==5864384
    print("digit slot counts reconstructed from native groups")


def patterns():
    def balanced(x):
        return (x+8)%16-8
    def g(z):
        return 2*balanced((z-balanced(z))//16)**2-43
    for r in range(1,5):
        for p in (0,1):
            seq=[g(i)**r for i in range(p,256,2)]
            assert all(len(set(seq[(8*k-4+j)%128] for j in range(8)))==1 for k in range(16))
            assert sum(seq[::2])==sum(seq[1::2])
    assert sum(g(i) for i in range(256))==0
    assert sum(g(i)**2 for i in range(256))==256*1513
    assert (63+63)%128==126
    xs=list(product((-1,1),repeat=6))
    def avg(v):
        assert sum(v)%len(xs)==0
        return sum(v)//len(xs)
    a=[x[0]*x[1]+x[2]*x[3] for x in xs]
    z=[x+y[4]*y[5]+3*y[0]*y[4] for x,y in zip(a,xs,strict=True)]
    assert avg(z)==0 and avg([u*u for u in z])==12
    assert avg([u*u for u in z])!=avg([u*u for u in a])+1
    print("both parity grids and nonzero cross-block variance")


def tariff(j):
    if j<80:
        return D(1934520417)/2000**4
    if 96<=j<120:
        return D(3541087230)/1900**4
    if j<240:
        return D(866939792)/2000**4
    if j<272:
        return D(895619524)/1900**4
    return D(858345219)/1900**4


def bound(wide,rows):
    if wide:
        one,two,three,four,first,pair=339,601000,612000000,1221000000000,243,452000
    else:
        one,two,three,four,first,pair=265,453000,327000000,583000000000,220,398000
    root4=lambda x:D(x).sqrt().sqrt()
    middle=root4(four)
    penalty=D(0)
    for r in range(512):
        j=(3*r+2)%512
        suffix=0
        for i in (r,r+512):
            if 432<=i<752 or 768<=i<832:
                suffix+=224
            elif i<840:
                suffix+=14336
        a=D(330 if rows==11 else 339)-D(1368)*(28672-suffix)/10**6
        b=D(39 if wide else 37)
        if r<448:
            if 277<=r<=340:
                b+=15
            else:
                a+=15
        error=(b*(2*a+b)).sqrt()
        full=a+b
        x=D(two).sqrt()*a
        y=x+2*middle*error
        mixed31=D(three)*a+middle**3*2*error
        mixed13=4*(one*a**3+error*(y*full+x*(full+a)))
        direct13=4*y*full**2
        quartic=four+4*mixed31+6*y*y+4*min(mixed13,direct13)+16*full**4
        second=pair+2*(first*a+D(pair).sqrt()*error)+full**2
        q=(root4(quartic)+31)**4
        s=(second.sqrt()+31)**2
        f=q+296808632440+6*314704*s+4*8241600*270+30000
        if j<240 and not 96<=j<120:
            n=157353
            f+=6*n*(314705+s)+3*n**2+8*n*397*270+root4(f)**3/250
        penalty+=tariff(j)*f
    gap=509440000000-D('0.72')*511903766800
    total=D('0.000131')+D('1.051')*penalty*200*7/(199*2500*gap)
    assert total<D('0.01')
    return ceil(total*10**6)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    layouts()
    patterns()
    for profile in ((False,11),(False,3),(True,11)):
        print("coarser arithmetic, wide, rows, ppm",*profile,bound(*profile))
