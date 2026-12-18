from fractions import Fraction as F
from hashlib import sha256
from math import ceil, isqrt
from pathlib import Path
from runpy import run_path
from orders import ROOT
from pricesliced import projected, prices, c, ETA, NEW, grid, fourth_up, tariff_fourth
from estimate import complete, joint, placement
from carried_modes import support, moment

rounded=run_path(str(ROOT/"earlyspan/prices.py"))["charge"]


def price(width):
    mu,moments,fourth=projected(16,48) if width==64 else projected(3,20)
    data=[tuple(max(grid.block(p)[j] for p in part) for j in (1,2,6)) for part in c.parts(296)]
    data.extend([(moments[1],moments[2],moments[6])]*4)
    w=[1+isqrt(x[1]) for x in data]
    base=c.baseline()+32*(mu-grid.moments(0)[0])
    ratio,_,h=c.parameters(base)
    first,second,sixth=[sum(x[k]*F(sum(w),weight)**(n-1) for x,weight in zip(data,w,strict=True))*h**n
                        for k,n in enumerate((1,2,6))]
    t=grid.START*grid.RHO
    inv=fourth_up(t*(1+4*first+20*second+1000*sixth))
    fixed=t*(sixth/ETA**6+2368*F(c.MASS-c.square_cdf(1)[c.CAP],c.MASS))
    fixed+=F(1,2**77)+grid.TAIL+c.OPENING+F(1,2**39)+c.EXCEPTION+NEW
    assert NEW>=F(1,2**31)
    fees=[fourth_up(t*tariff_fourth(i))*band[2] for i,band in enumerate(c.BANDS)]
    delta=fourth_up(t*fourth)-fees[0]/5
    for profile in (1,2,3,4,7):
        penalty=0
        for j,i in enumerate(prices["COLUMNS"]):
            y=complete(joint(profile,11,*placement(j)),i<2)
            penalty+=(fees[i]+delta*(j<32))*y/prices["capacity"](i)
        exact=penalty*inv*ratio/base+fixed
        ppm=rounded(width,profile)
        assert ceil(exact*10**6)==ppm<10000
        print("Direct rational rounded per trillion",ceil(exact*10**12))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert sha256(Path("levels.txt").read_bytes()).hexdigest()==(
        ROOT/"slices/hits.log").read_text().splitlines()[-1].split()[-1]
    support()
    prices["setup"]()
    for h in (1,2,3,4,7):
        print("Multiplicity and outer norms",h,*(moment(i,h,1,F(8,i)) for i in range(1,5)))
    price(64)
    price(23)
