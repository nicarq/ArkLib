from fractions import Fraction as F
from hashlib import sha256
from math import ceil, isqrt
from pathlib import Path
from family import ROOT
from pricesliced import projected, prices, grid, c, ETA, NEW, fourth_up, tariff_fourth
from estimate import joint, placement, complete


def totals(width,costs,transfer):
    mu,row,fourth=projected(3,20) if width==23 else projected(16,48)
    data=[tuple(max(grid.block(q)[k] for q in part) for k in (1,2,6)) for part in c.parts(296)]
    data.extend([(row[1],row[2],row[6])]*4)
    sizes=[1+isqrt(x[1]) for x in data]
    mean=c.baseline()+32*(mu-grid.moments(0)[0])
    factor,_,h=c.parameters(mean)
    weights=[F(sum(sizes),size) for size in sizes]
    first,second,sixth=[h**power*sum(x[i]*w**(power-1) for w,x in zip(weights,data,strict=True))
                        for i,power in enumerate((1,2,6))]
    reciprocal=fourth_up(transfer*(1+4*first+20*second+1000*sixth))
    fixed=transfer*sixth/ETA**6+2368*transfer*F(c.MASS-c.square_cdf(1)[c.CAP],c.MASS)
    fixed+=F(1,2**77)+grid.TAIL+c.OPENING+F(1,2**39)+c.EXCEPTION+NEW
    delta=fourth_up(transfer*fourth)-costs[0]/5
    for profile in (1,3):
        penalty=0
        for j,i in enumerate(prices["COLUMNS"]):
            val=costs[i]+delta*(j<32)
            moment=complete(joint(profile,11,*placement(j)),i<2)
            penalty+=val*moment/prices["capacity"](i)
        rounded=ceil((penalty*reciprocal*factor/mean+fixed)*10**12)
        expected=next(int(line.split()[-2]) for line in (ROOT/"earlyspan/prices.log").read_text().splitlines()
                      if list(map(int,line.split()[-5:-3]))==[width,profile])
        assert rounded<=expected<rounded+10
        print("Width, h, exact rational rounded per trillion, conservative",width,profile,rounded,expected)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert sha256(Path("levels.txt").read_bytes()).hexdigest()==(
        ROOT/"slices/hits.log").read_text().splitlines()[-1].split()[-1]
    prices["setup"]()
    transfer=grid.START*grid.RHO
    norms=[fourth_up(transfer*tariff_fourth(i))*c.BANDS[i][2] for i in range(5)]
    assert list(map(ceil,norms))==[1934520417,866939792,895619524,858345219,3541087230]
    print("Actual costs rounded up",list(map(ceil,norms)))
    for size in (23,64):
        totals(size,norms,transfer)
