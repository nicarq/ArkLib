"""Independent enclosure of the paper's fixed-point tables at both degrees."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import re
import json

ONE=2**61
SCALE=2**48


def atan_interval(q):
    s=i=0
    while (term:=ONE//((2*i+1)*q**(2*i+1)))>0:
        s+=(-1)**i*term
        i+=1
    return s-i-1,s+i+1


def ceil_div(x,y):
    return -(-x//y)


def point(d,r,odd):
    al,ah=atan_interval(5)
    bl,bh=atan_interval(239)
    angle=((16*al-4*bh)*r//d,ceil_div((16*ah-4*bl)*r,d))
    def mul(u,v):
        assert min(*u,*v)>=0 and u[1]*v[1]<2**127
        return u[0]*v[0]//ONE,ceil_div(u[1]*v[1],ONE)
    square=mul(angle,angle)
    p=angle if odd else (ONE,ONE)
    lo,hi=p
    for i in range(1,13):
        p=mul(p,square)
        f=factorial(2*i+odd)
        a,b=p[0]//f,ceil_div(p[1],f)
        lo,hi=(lo+a,hi+b) if i%2==0 else (lo-b,hi-a)
    tail=ceil_div(mul(p,square)[1],factorial(26+odd))
    return lo-tail,hi+tail


def build(d):
    entries=[[point(d,j,e) for e in [0,1]] for j in range(d//4+1)]
    tables=[[],[]]
    maximum=0
    for t in range(2*d):
        j=min(t,2*d-t)
        k=min(j,d-j)
        r=min(k,d//2-k)
        for axis,flip in enumerate((j>d//2,t>d)):
            l,h=entries[r][axis^(k>d//4)]
            if flip:
                l,h=-h,-l
            l,h=l//8192,ceil_div(h,8192)
            m=(l+h)//2
            maximum=max(maximum,m-l,h-m)
            tables[axis].append(m)
    return tables,maximum


def direct_check(d,tables,error):
    """Test every coordinate against rational Taylor polynomials on the entire circle."""
    def atan(x):
        return sum(F((-1)**k,(2*k+1)*x**(2*k+1)) for k in range(25))
    pi=16*atan(5)-4*atan(239)
    angle_error=16*F(1,5**51)+4*F(1,239**51)
    unit=10**30
    for j in range(2*d):
        x=F(int(pi*j/d*unit),unit)
        for offset in (0,1):
            approx=sum((-1)**k*x**(2*k+offset)/factorial(2*k+offset) for k in range(35))
            tail=F(7**(70+offset),factorial(70+offset))
            assert abs(tables[offset][j]-SCALE*approx)+SCALE*(tail+2*angle_error+F(1,unit))<=error


def verify():
    result={}
    for d,l1,R,h in [(64,53,18,600),(128,31,13,351)]:
        tables,error=build(d)
        direct_check(d,tables,error)
        if d==64:
            source=Path("refs/static_base.rs").read_text()
            for name,values in zip(("BASE_COS","BASE_SIN"),tables):
                data=source.split(f"static {name}:")[1].split("= [")[1].split("];")[0]
                assert list(map(int,re.findall(r"-?\d+",data)))==values
            assert f"EPS_ROOT: i128 = {error};" in source
        assert error<=4 and 8*(4*l1)**2 < h*h
        assert 2*((SCALE+2*error)*l1)**2 < 2**127 and (SCALE*R)**2 < 2**127
        result[d]=dict(max_error=error,cosine=tables[0],sine=tables[1])
    return result


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    print(json.dumps(verify(),indent=2))
