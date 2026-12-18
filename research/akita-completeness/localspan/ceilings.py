from fractions import Fraction as F
from math import ceil
from pathlib import Path
from runpy import run_path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"pairedlaw"))
from charge import prices, parameters, complete_column, placement, ceiling
from rejection import c, grid, fourth_up, tariff_fourth, ETA, NEW
profiles = run_path(str(ROOT/"pairedlaw/profiles.py"))


def recompute():
    prices["setup"]()
    assert not c.aggregate.cache_info().currsize
    c.PAIRS = tuple((a,) for a in range(4))
    assert list(c.parts(300))[-4:] == [[(0,)]]*4
    mean = c.baseline()
    ratio,_,h=c.parameters(mean)
    first,second,sixth=(x*h**n for x,n in zip(c.aggregate(300),(1,2,6),strict=True))
    t=grid.START*grid.RHO
    inverse=fourth_up(t*(1+4*first+20*second+1000*sixth))
    fees=[fourth_up(t*tariff_fourth(i))*c.BANDS[i][2] for i in range(5)]
    cutoff=2400*t*F(c.MASS-c.square_cdf(1)[c.CAP],c.MASS)
    tail=t*sixth/ETA**6
    reserve=cutoff+F(1,2**77)+grid.TAIL+c.OPENING+F(1,2**39)+c.EXCEPTION+NEW
    assert NEW==F(1,2**30)
    records=(ROOT/"freeimage/rejection.log").read_text().splitlines()
    assert [mean,ceil(inverse*10**9)]==list(map(int,records[-4].split()[-2:]))
    rounded_fees=list(map(int,records[-3].split()[-5:]))
    assert [ceil(x) for x in fees]==rounded_fees
    assert [ceil(x*10**12) for x in (tail,reserve)]==list(map(int,records[-2].split()[-2:]))
    multiplier = F(1052659524,10**9)*F(200,199)*F(7,2500)/(509440000000-mean*F(18,25))
    fixed=F(145293036+445916,10**12)
    assert multiplier>=inverse*ratio/mean and fixed>=tail+reserve
    parameters[128]=rounded_fees,rounded_fees[0],multiplier,fixed
    for n in [0,7]:
        total=tail+reserve
        for j,i in enumerate(prices["COLUMNS"]):
            y=complete_column(n,n,*placement(j),i<2)
            total+=fees[i]*inverse*ratio*y/(mean*prices["capacity"](i))
        ppm=ceiling(128,[(n,n)]*512)
        assert ceil(total*10**6)==ppm
        print("Per side, unrounded arithmetic ceiling per trillion, ppm",n,ceil(total*10**12),ppm)
    assert len(profiles["ROWS"])==57
    for d,limit in enumerate((8998,9232,9567,10063)):
        profiles["distribution"](128,set(profiles["ROWS"]),d,limit)
    profiles["distribution"](128,set(range(33,60)),3,36145)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    recompute()
