from fractions import Fraction as F
from math import ceil
import sys
from family import ROOT

sys.path.insert(0,str(ROOT/"partialrank"))
from estimate import joint, complete, placement, prices, c, NEW


def charge(size,h):
    costs=(1934520417,866939792,895619524,858345219,3541087230)
    if size==64:
        mean,inverse,tail,first=512338400688,1056369600,179978195,2004922673
    else:
        assert size==23
        mean,inverse,tail,first=513804708048,1068475285,344786509,2269066951
    record=(ROOT/"freerows/pricesliced.log").read_text().splitlines()
    pos=next(i for i,s in enumerate(record) if s.startswith("Window,") and s.endswith(f" {mean} {first}"))
    assert record[pos+1].split()[-5:-2]==[str(inverse),str(tail),"445612"]
    assert NEW>=F(1,2**31)
    assert [j for a in range(4) for j in c.columns(29,a)]==list(range(32))
    assert all(i==0 for i in prices["COLUMNS"][:32])
    penalty=0
    for j,i in enumerate(prices["COLUMNS"]):
        cost=first if j<32 else costs[i]
        values=joint(h,11,*placement(j))
        penalty+=F(cost*complete(values,i<2),prices["capacity"](i))
    gap=509440000000-mean*F(18,25)
    ratio=F(200,199)*F(7,2500)/gap
    variable=penalty*F(inverse,10**9)*ratio
    total=variable+F(tail+445612,10**12)
    ppm=ceil(total*10**6)
    print("Width, multiplicity, variable and total per trillion, ppm",
          size,h,ceil(variable*10**12),ceil(total*10**12),ppm)
    return ppm


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert charge(64,1)==6149
    assert charge(64,3)==6845
    assert charge(23,1)==6514
    assert charge(23,3)==7233
