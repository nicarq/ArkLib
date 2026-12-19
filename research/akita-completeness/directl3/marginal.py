from collections import Counter
from direct import (N, UNIT, POWER, RHO, TRANSFER, F, Path, abscissae, cache,
                    ceil, certificates, json, read_prices)

MEAN=F(399,640)
LEVELS=read_prices()


def allowance(j):
    return (120,56,50,49)[(j>=80)+(j>=240)+(j>=272)]*10**7


@cache
def slope(e,base,k):
    grid=abscissae(k)
    start=e//50+1
    fixed=max(LEVELS[start],base)
    num,den=0,1
    for i in range(1,len(LEVELS)-start):
        value=LEVELS[start+i]-fixed
        if value*den>num*grid[i]:
            num,den=value,grid[i]
    assert num>=0 and den>0
    assert all((fee-fixed)*den<=num*cost
               for fee,cost in zip(LEVELS[start:],grid))
    return fixed-base,F(num,den)


def debit(e,base,width,variance=12714):
    assert width>=0 and variance>=0
    best=N*UNIT-base
    chosen=0
    for k in range(2,15):
        fixed,rate=slope(e,base,k)
        d=fixed+ceil(rate*(UNIT*variance+k*width**4))
        if d<best:
            best,chosen=d,k
    assert best>=0
    return best,chosen


def ppm(charge,threshold):
    assert MEAN<threshold
    return ceil((TRANSFER*charge/(threshold-MEAN)+POWER)*10**6)


def evaluate(name,cells,rows):
    nominal=actual=0
    bins=[0]*4
    counts=Counter()
    for j,e,w in certificates(name,cells,rows):
        fixed=allowance(j)
        d0,_=debit(e,fixed,1419 if j<240 else 1299)
        d,k=debit(e,fixed,w)
        assert d<=d0
        nominal+=d0
        actual+=d
        bins[(j>=80)+(j>=240)+(j>=272)]+=d
        counts[k]+=1
    standard=F(nominal,N*UNIT)
    raw=F(actual,N*UNIT)
    assert sum(bins)==actual and sum(counts.values())==N
    assert raw<=standard<F(1419,10**6)
    print(name,ceil(10**9*raw),ppm(standard,RHO),ppm(raw,RHO),ppm(raw,1))
    print(name,"by band, ppb of total",*(ceil(F(v,N)) for v in bins))


def budget():
    assert sum(allowance(j) for j in range(N))==MEAN*N*UNIT
    assert TRANSFER*F(1419,10**6)/(RHO-MEAN)+POWER<F(4,1000)
    assert TRANSFER*F(1498,10**6)/(1-MEAN)+POWER<F(4,1000)
    assert MEAN**4096<=POWER
    assert F(251,250)*(1-F(32792826,10**10))*(1-F(15,10**10))>1
    assert F(251,250)*1492<=1498 and F(251,250)*1413<=1419
    print("initial thresholds in ppm for rejection and exhaustion",1413,1492)
    for q,paid,residual in ((RHO,1355,63),(1,1430,67)):
        assert TRANSFER*paid<=(q-MEAN)*3820
        result=F(3820,10**6)+POWER+TRANSFER*F(251,250)*F(residual,10**6)/(q-MEAN)
        assert result<F(4,1000)
        print("direct complement",q,paid,residual,"upper ppb",ceil(result*10**9))
    for j in (0,80,240,272):
        assert debit(54000,allowance(j),10**9)[0]==N*UNIT-allowance(j)
        assert debit(36000,allowance(j),0,0)[0]==0
    assert LEVELS[(45808+49)//50]<min(allowance(j) for j in range(N))
    print("allowance",MEAN,"integral thresholds in ppm",1419,1498)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    budget()
    print("prefix charge_ppb nominal_bad_ppm actual_bad_ppm actual_exhaustion_ppm")
    for name,(cells,rows) in json.loads(Path("inputs.json").read_text()).items():
        evaluate(name,cells,rows)
