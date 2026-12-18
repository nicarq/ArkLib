from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import ceil
from pathlib import Path
from mask_cross import CASES, joint, complete, placement
from front import ROOT, H0, CELL, BALL, TRANSFER
from integrate import c, grid, ETA, UNIT, denominator, fourth_up, tariff_fourth

WIDTHS=(2000,2000,1900,1900,1900)
COLUMNS=tuple(c.band(j) for j in range(512))


@cache
def fourth_cost(exponent):
    assert exponent==4
    return [max(0,50*i-49)**4 for i in range(len(grid.prices()))]


def capacity(i):
    return WIDTHS[i]**4


def setup():
    bands=[]
    for i,m in enumerate((5,4,5,5,4)):
        opening=4816 if i<2 else CELL if i==4 else 0
        center=19264+H0+224*(i in (1,2,4))+opening
        bands.append((50*ceil(F(center,50)),WIDTHS[i],m,4))
    assert not grid.tariff.cache_info().currsize
    grid.TYPES=c.BANDS=tuple(bands)
    grid.costs=fourth_cost
    grid.capacity=capacity
    for j,i in enumerate(COLUMNS):
        assert bands[i][2]==sum(j in c.columns(b,a) for b in range(30) for a in range(10))
        opening=CELL if 96<=j<120 else 4816 if j<240 else 0
        assert bands[i][0]-50<19264+H0+224*(80<=j<272)+opening<=bands[i][0]
    print("centers, widths, counts and exponent",bands)


def charge():
    mean=c.baseline()
    first,second,sixth=c.aggregate(300)
    ratio,_,h=c.parameters(mean)
    first,second,sixth=first*h,second*h*h,sixth*h**6
    transfer=grid.START*grid.RHO
    large=transfer*sixth/ETA**6
    inverse=fourth_up(transfer*(1+4*first+20*second+1000*sixth))
    prices=[fourth_up(transfer*tariff_fourth(i))*c.BANDS[i][2] for i in range(5)]
    cutoff=2400*transfer*F(c.MASS-c.square_cdf(1)[c.CAP],c.MASS)
    other=cutoff+F(1,2**77)+grid.TAIL+c.OPENING+F(1,2**39)+c.EXCEPTION
    print("baseline, reciprocal per billion",mean,ceil(inverse*UNIT))
    print("column fourth norms",*(ceil(x) for x in prices))
    assert mean==511903766800 and inverse<=F(1050687772,UNIT)
    assert large<=F(129375,10**9)
    assert all(p<=x for p,x in zip(prices,(1934520417,866939792,895619524,858345219,3541087230),strict=True))
    for (profile,count),ppm in zip(CASES,(6720,6925,9235),strict=True):
        penalty=0
        for j,i in enumerate(COLUMNS):
            values=joint(profile,count,*placement(j))
            penalty+=prices[i]*complete(values,i<2)/capacity(i)
        estimate=penalty*inverse*ratio/mean
        exceptional=other+(TRANSFER/BALL if profile==3 else 0)
        total=estimate+large+exceptional
        assert exceptional<F(1,10**6)
        assert ceil(total*10**6)==ppm<10000
        print("profile, rows, penalty, reciprocal tail, exceptions per trillion",profile,count,
              *(ceil(10**12*x) for x in (estimate,large,exceptional)))
        print("joint L3 allowance per trillion and ppm",ceil(total*10**12),ceil(total*10**6))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert sha256(Path("levels.txt").read_bytes()).hexdigest()==(
        ROOT/"slices/hits.log").read_text().splitlines()[-1].split()[-1]
    denominator()
    setup()
    print("price inequalities",sum(grid.verify(i) for i in range(5)))
    charge()
