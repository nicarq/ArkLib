"""Second integer calculation. All angles, recurrences and grid limits are recomputed."""
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
import json
import sys

S = 10**30
UNIT = 10**9


def arctan(d):
    return sum(F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(30))


def trig(x):
    re = sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(20))
    im = sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(20))
    return int(S*re),int(S*im)


def rotations(d,n,end):
    pi = 16*arctan(5)-4*arctan(239)
    assert 16*F(1,5**61) + 4*F(1,239**61) < F(1,S)
    assert 3<pi<F(22,7) and F(8,5)**40*S < factorial(40)
    # Keep a rational of bounded size before taking powers.
    steps=[]
    for j in range(d//2+1):
        t = F(int(S*pi*j/d),S)
        co,_ = trig(t)
        steps.append(trig(F(co,S*n)))
    assert all(0 < a*a+b*b < (S+20)**2 for a,b in steps)
    assert (50*end)*10**18 < S
    re,im=[S]*len(steps),[0]*len(steps)
    all_re=[re]
    for _ in range(end):
        nxt,other=[],[]
        for (a,b),x,y in zip(steps,re,im):
            nxt.append((a*x-b*y)//S)
            other.append((a*y+b*x)//S)
        re,im=nxt,other
        assert max(map(abs,re))<=2*S and max(map(abs,im))<=2*S
        all_re.append(re)
    return all_re


def cover(d,n,start,stop):
    """One column per horizontal interval. Prove bounds for the whole column."""
    slope=79 if d==128 else 39
    a,b=(F(1,2),F(0)) if d==128 else (F(3,2),F(4,5))
    freq=2 if not b else 4
    mat=rotations(d,n,stop*freq)
    q=d*S*S

    def scalar(i,j):
        xs,ys=mat[i],mat[j]
        return S*(xs[0]+ys[0])+2*sum(t*u for t,u in zip(xs[1:-1],ys[-2:0:-1]))

    # Coefficients of 1, |m1|, |m2|, m2, m4, |m1+m3| from the two-variable product.
    coeff=(1+(a*a+b*b)/2,2*a,2*b,a*a/2,b*b/2,a*b)
    cost=sum(x*f for x,f in zip(coeff,[0,1,4,4,16,10]))
    pad=cost/(8*n*n)+F(1,10**11)
    c0,c1,c2,c3,c4,c5=[int(800*x) for x in coeff]
    assert all(F(int(800*x),800)==x for x in coeff)
    offset=(pad+F(c0,800))*UNIT
    start_up=-(-offset.numerator//offset.denominator)

    def vertex(i,j):
        p=scalar(i,j)
        r=scalar(2*i,2*j)
        value=c1*abs(p)+c3*r
        if b:
            value+=c2*abs(r)+c4*scalar(4*i,4*j)+c5*abs(p+scalar(3*i,3*j))
        return start_up-((-UNIT*value)//(800*q))

    total=count=0
    prev=[]
    for i in range(start,stop):
        count_y=-(-(i+1)//slope)
        assert (count_y-1)*slope < i+1 <= count_y*slope
        while len(prev)<=count_y:
            prev.append(vertex(i,len(prev)))
        new=[vertex(i+1,j) for j in range(count_y+1)]
        top=[max(x,y) for x,y in zip(prev,new)]
        total += sum(max(x,y)**(d//2) for x,y in zip(top,top[1:]))
        count += count_y
        prev=new
    j=11 if d==64 else 0
    factor=F(2*d,3*n*n*comb(d,31)*comb(d-31,j))/a**31/b**j
    return factor*F(total,UNIT**(d//2)),count


def second_integral(d,m,upper,T):
    """Taylor majorant computed by direct polynomial multiplication in t²."""
    L,R,h,n=(F(1),18,600,62) if d==64 else (F(19,10),13,351,106)
    f=[F((-1)**i*m[i],m[0]*4**i*factorial(i)**2) for i in range(n+1)]
    g=[F((-1)**i*R**(2*i),4**i*factorial(i)**2) for i in range(n+1)]
    out=0
    for i in range(n+1):
        s=sum(f[k]*g[i-k] for k in range(i+1))
        for power,scale in [(0,1),(1,F(-3,2*T)),(3,F(1,2*T**3))]:
            exponent=2*i+power+2
            out+=s*scale*L**exponent/exponent
    floor=F(13,50*R)*(F(3*T,8)-F(10,R))-F(h*T**3,24*2**48)
    alpha=F(23491,100000) if d==64 else F(48027,100000)
    assert floor>0
    return out,(out+upper)*d/(2*alpha*floor)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    T=5376
    result={}
    for d in [128,64]:
        boxes=[(3,5,3*T)] if d==128 else [(16,15,32),(4,8,4*T)]
        bounds=[cover(d,*z) for z in boxes]
        high=sum(t for t,_ in bounds)
        m=json.loads(Path("results/moments.json").read_text())[str(d)]
        low,delta=second_integral(d,m,high,T)
        print(d,'low',float(low),'high',float(high),'excess',float(delta),file=sys.stderr)
        assert 0<delta<(F(187,100000) if d==64 else F(91,100000))
        result[d]=dict(cells=sum(n for _,n in bounds), T=T, low=str(low), high=str(high),
                       excess=str(delta), display=[float(x) for x in (low,high,delta)])
        print(d,result[d]["cells"],result[d]["display"],file=sys.stderr)
    print(json.dumps(result,indent=2))
