from math import ceil
from digit_law import EXCEPTION, M2, M3, M4, TARGET, F
from prices_full import UNIT, TYPES, START, RHO, TAIL, t, baseline, aggregate, capacity
from cubic import harmonic, up_sqrt, root4, fourth

RATE=F(47,50)
CENTER=640
SECOND=35
FOURTH=52
LINEAR=2*UNIT
MATCHING=8*UNIT
REMAINDER=31700


def width(a,b,st,mh,n):
    assert 0<=TARGET[1]<=1 and TARGET[2]<=1 and TARGET[4]==UNIT
    assert int(M2)==M2 and int(M4)==M4 and M3>0
    v=int(M2)+a+1
    q=int(M4)+6*int(M2)*a+b+TARGET[4]
    raw=fourth((up_sqrt(v)+st)**2,root4(q)+mh,1,n)-n*n
    return root4(raw)


def ratio(i,w,c,high,rem):
    base,_,m,k=TYPES[i]
    u=2*9632+c+high+224*(i in (1,2))+14336*(i==4)
    gap=max(0,u-base)
    return F(UNIT*rem+k*(w+gap)**4,capacity(i))


def check_limits():
    a,b=harmonic((0,LINEAR,MATCHING,0))
    assert (1513*416)%4==0
    print("middle second and fourth bounds",a,b)
    for i in range(5):
        c,n=(4816,1513*416//4+1) if i in (0,1,4) else (0,0)
        w=width(a,b,SECOND,FOURTH,n)
        r=ratio(i,w,c,CENTER,REMAINDER)
        print("type, fourth root ceiling, ratio in millionths",i,w,ceil(10**6*r))
        assert r<=RATE
    assert ratio(3,width(a,b,SECOND,FOURTH,0),0,CENTER+1,REMAINDER)>RATE


def allowance(plan,m,rate=RATE):
    count=296 if plan=="blind" else plan
    first,second,sixth=aggregate(plan)
    p,c,h=t.parameters(m)
    p*=rate
    c*=rate
    assert 0<c<=F(7,500) and p>=c/5
    cost=p+c*h*first+F(5,4)*c*h*h*second+F(5,4)*h**6*sixth
    cutoff=8*count*F(t.MASS-t.square_cdf(1)[t.CAP],t.MASS)
    return START*RHO*(cost+cutoff)+F(1,2**77)+TAIL+EXCEPTION


def results():
    check_limits()
    full=allowance(126,400*UNIT,F(1))
    assert full<F(5112,10**6)
    print("all roots, rate one, budget 400 billion, total per trillion",ceil(10**12*full))
    for plan in (126,296,300,"blind"):
        origin=baseline(plan)
        choices=(505,510) if plan=="blind" else (400,450)
        for m in [origin]+[i*UNIT for i in choices]:
            v=allowance(plan,m)
            assert v<F(1,100)
            print("plan, budget, excess over mean, total ppm",plan,m,m-origin,ceil(10**6*v))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    results()
