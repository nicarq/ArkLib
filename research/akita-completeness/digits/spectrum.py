from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

GRID = 2**640
UNIT = 2**128
ROOT = 10**7
COEFS = (-28821,6343,-3042,1448,-930,478,-253)

def up(n,d):
    return -(-n//d)

def sqrt_up(n):
    return isqrt(n-1)+1 if n else 0

def table():
    g = GRID
    lo = hi = 0
    for _ in range(7):
        lo = isqrt((g+lo)*g//2)
        hi = sqrt_up(up((g+hi)*g,2))
    arr = [(g,g),(lo,hi)]
    for k in range(2,257):
        a,b = arr[-1]
        c,d = arr[-2]
        arr.append((2*min(a*lo,a*hi)//g-d,up(2*max(b*lo,b*hi),g)-c))
    assert arr[-1][0]<=-g<=arr[-1][1] and arr[128][0]<=0<=arr[128][1]
    assert all(0<=b-a<2**400 for a,b in arr)
    return arr

COS = table()

def cos(k):
    k %= 512
    return COS[min(k,512-k)]

def digits(z):
    x = (z+8)%16-8
    return x,((z-x)//16+8)%16-8

def magnitude(v,f):
    def part(k):
        a = b = 0
        for j,x in enumerate(v):
            assert x>=0
            lo,hi = cos(2*j*f+k)
            a += lo*x
            b += hi*x
        return max(abs(a),abs(b))
    return up(sqrt_up(part(0)**2+part(-128)**2)*UNIT,GRID*len(v))

def majorant():
    slack = []
    for z in range(256):
        t = sum(min(a*v for v in cos((2*z+1)*k)) for k,a in enumerate(COEFS,1))
        slack.append(t+(25240-1000*digits(z)[1]**2)*GRID)
    assert min(slack)>0
    return [0]+[up(abs(b)*UNIT,1000) for b in COEFS]+[0]*121

@lru_cache(None)
def spectrum(label):
    if label=="major":
        return F(25240,1000),64,majorant()
    if label=="sumMajor":
        a = majorant()
        c,_,v = spectrum("low")
        return c+F(25240,1000),128,[x+y for x,y in zip(v,a)]
    obs = dict(low=lambda x,y:x*x, middle=lambda x,y:y*y,
               both=lambda x,y:x*x+y*y, overlap=lambda x,y:x*x*y*y)
    v = [obs[label](*digits(z)) for z in range(256)]
    center = F(sum(v)+abs(sum(v[::2])-sum(v[1::2])),256)
    assert center==dict(low=22,middle=F(43,2),both=F(87,2),overlap=473)[label]
    a = [0]+[2*magnitude(v,k) for k in range(1,128)]+[0]
    if label=="middle":
        assert len({sum(v[i::16]) for i in range(16)})==1
        for k in range(16,128,16):
            a[k]=0
    return center,max(v),a

@lru_cache(None)
def uniform_digit(a):
    if a==0:
        return UNIT
    if a%16==0:
        return 0
    return min(UNIT,magnitude([1]*16,a))

@lru_cache(None)
def decay(f,limit):
    lower = 0
    for j in range(1,limit+1):
        m = j*j
        rhs = uniform_digit(f*j%256)*ROOT**m
        if lower**m*UNIT>=rhs:
            continue
        lo,hi = lower,ROOT
        while lo+1<hi:
            mid = (lo+hi)//2
            if mid**m*UNIT>=rhs:
                hi = mid
            else:
                lo = mid
        assert hi**m*UNIT>=rhs
        lower = hi
    return lower

@lru_cache(None)
def prices(label,limit,end):
    c,b,a = spectrum(label)
    vals = [0]*(end//2+1)
    for f,mass in enumerate(a):
        if f%16==0 or not mass:
            continue
        r = decay(f,limit)
        p = UNIT
        for j in range(len(vals)):
            vals[j] += up(mass*p*(UNIT+3*p),4*UNIT**2)
            p = up(p*r*r,ROOT**2)
    assert all(x>=y for x,y in zip(vals,vals[1:]))
    return c,b,vals,sum(a),any(a[16::16])
