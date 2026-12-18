import csv
from fractions import Fraction as F
from itertools import product
from math import ceil

from cubic import ROOT
from tariff import (A, B, BANDS, CAP, LIMIT, MASS, PASS, SCALE, STEPS, UNIT, V,
                    allowance, charge, grid, tariff)


def third():
    for p,target in enumerate((7104,3072)):
        x = [j*j-22+p for j in range(-8+p,8,2)]
        assert sum(x)==0 and sum(i**3 for i in x)==8*target
    deviations = [F(2*j*j-43,2) for j in range(-8,8)]
    assert sum(deviations)==0
    assert sum(x*x for x in deviations)==16*F(1513,4)
    assert sum(x**3 for x in deviations)==16*5151
    assert sum(x**4 for x in deviations)<=16*3*F(1513,4)**2
    q = 2**32-99
    r = F(2**32,q)**128
    err = F(9,q**4)
    lower = 5151
    for a,b in product(range(33),range(97)):
        if a+b==0:
            continue
        loss = F(99*(a+b),2**32)*(F(85,2)*(a+2*b))**3
        bound = 5151*(a+8*b)-loss-err*(224*1200)**3
        assert bound>0
        lower = min(lower,bound)
        n = F(1513,4)*(a+4*b)
        assert 3*r*n*n+err*(224*1200)**4<=3*(ceil(n)+1)**2
    print("positive third moment for 3200 nonempty projection counts, lower integer",int(lower))


def minimizer(k,cap,g):
    if unit_derivative(k,cap,g)<=0:
        return cap,cap
    x = 0
    for bit in reversed(range(14)):
        y = x+(1<<bit)
        if y<cap and unit_derivative(k,y,g)<=0:
            x = y
    return x,x+1


def unit_derivative(k,x,g):
    return 10**9*x-2*k*(g-x)**3


def verify_prices(t):
    u,w,m,k = BANDS[t]
    data = tariff(t)
    contacts = [0]
    while contacts[-1]<CAP:
        i = contacts[-1]
        j = i+1
        for z in range(i+2,CAP+1):
            if (data[z]-data[i])*(j-i)<=(data[j]-data[i])*(z-i):
                j = z
        contacts.append(j)
    slopes = [F(data[j]-data[i],j-i) for i,j in zip(contacts,contacts[1:])]
    assert min(slopes)>=0 and slopes==sorted(slopes)
    for i,j,s in zip(contacts,contacts[1:],slopes):
        assert all(data[z]>=data[i]+(z-i)*s for z in range(i,j+1))
    grid_prices = [p for _,p in STEPS]+[512*10**9]
    q = 10**9*31700+k*w**4
    costs = [0]
    for g in range(1,104002,50):
        l,h = minimizer(k,7520,g)
        assert 0<=l<=h<=min(g,7520)
        assert unit_derivative(k,l,g)<=0 and (h==7520 or unit_derivative(k,h,g)>=0)
        c = 10**9*l*l+k*(g-h)**4
        assert c==charge(g,7520,k)
        costs.append(c)
    i = count = 0
    for s in range(0,m*CAP+1,50):
        while m*contacts[i+1]<s:
            i+=1
        z = contacts[i]
        floor = m*data[z]+(s-m*z)*slopes[i]
        offset = (u+s+49+49)//50
        lhs = 2500*q*floor.denominator
        for h in range(offset,len(grid_prices)):
            assert grid_prices[h]*lhs<=floor.numerator*(1800*q+7*costs[h-offset])
            count+=1
    print("band, lower hull, inequalities",t,len(contacts),count)


def compare():
    assert max(grid())<MASS and sum(grid())==MASS
    assert (UNIT,SCALE,V,LIMIT,A,B,PASS)==(10**9,512*10**9,31700,509440000000,F(18,25),F(7,2500),F(200,199))
    assert (A*505*UNIT)<LIMIT
    assert PASS*B*505*UNIT/(LIMIT-A*505*UNIT)+F(199,200)**4096<F(9745,10**6)
    assert allowance(126,490*UNIT,F(9,1000))[2] < F(9546,10**6)
    assert allowance(296,480*UNIT,F(9,1000))[2] < F(9527,10**6)
    assert allowance(296,470*UNIT)[2] < F(7960,10**6)
    assert allowance(296,490*UNIT,F(9,1000))[2]>F(1,100)
    with (ROOT/"harmonics/results.tsv").open() as file:
        rows = list(csv.DictReader(file,delimiter="\t"))
    assert len(rows)==13 and max(int(r["selected_ppm"]) for r in rows)==8925
    for row in rows:
        fixed,bill = int(row["fixed"]),int(row["penalty"])
        assert 0<=fixed<LIMIT and bill>=0
        bound = PASS*bill/(LIMIT-fixed)+F(199,200)**4096
        assert ceil(10**6*bound)==int(row["selected_ppm"])
    print("13 earlier ratios below 9000 ppm, negative control above 1 percent")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    third()
    for index in range(4):
        verify_prices(index)
    compare()
