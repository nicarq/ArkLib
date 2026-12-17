"""A packed S3 control with orthogonal shifted columns and exact marginal laws."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb,ceil,isqrt
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'selection'))
from law import cylinders,split
Q=2**32-99
W=[1,2,2,2]*32
A=[3]*4+[4]*12+[14]*48+[4]*16+[0]*48

def physical(r,j):
    return tuple(a*(-1)**(((r*128+k)&j).bit_count()%2) for k,a in enumerate(A))

def logical(y):
    x=[0]*128
    for i in range(16):
        x[4*i]=y[i]
        x[64+4*i]=y[64+i]
        for c in range(1,4):
            a,b=y[16*c+i],y[128-16*c+i]
            assert (a-b)%2==0
            x[4*i+c]=(a-b)//2
            x[64+4*i+4-c]=(a+b)//2
    return x

def check_digits():
    assert 7*512-3312==34*8 and 11*512-3312==290*8
    maxlift=0
    for r in range(4):
        for j in range(0,512,8):
            planes=[logical(physical(r,j+t)) for t in range(8)]
            for x in zip(*planes):
                assert max(map(abs,x))<=7
                maxlift=max(maxlift,abs(sum(v*16**t for t,v in enumerate(x))))
    assert maxlift<Q//2
    return maxlift

def signed_law(values,k=31,limit=2**98):
    stride=17*8
    assert comb(len(values),k)*2**k<2**stride
    step=max(values)
    targets={}
    for n,w,pins in cylinders(len(values),k,limit):
        targets.setdefault(n,[]).append((w,pins))
    dp=[1]+[0]*k
    total=0
    def advance(z,a):
        return (z<<((step-a)*stride))+(z<<((step+a)*stride))
    for n in range(max(targets)+1):
        if n:
            for w in range(min(n,k),0,-1):
                dp[w]+=advance(dp[w-1],values[n-1])
        for w,pins in targets.get(n,[]):
            z=dp[w]
            for i in pins:z=advance(z,values[i])
            total+=z
    width=2*step*k+1
    buf=total.to_bytes(width*17,'little')
    law=[int.from_bytes(buf[i:i+17],'little') for i in range(0,len(buf),17)]
    assert sum(law)==limit*2**k and law==law[::-1]
    return law

@lru_cache(None)
def four(j):
    single=signed_law([A[(j-k)%128] for k in range(128)])
    p=int.from_bytes(b''.join(x.to_bytes(65,'little') for x in single),'little')
    buf=(p**4).to_bytes(65*(4*len(single)-3),'little')
    law=[int.from_bytes(buf[i:i+65],'little') for i in range(0,len(buf),65)]
    assert sum(law)==2**516 and law==law[::-1]
    return [(k-len(law)//2,v) for k,v in enumerate(law) if v]

def report():
    peak=check_digits()
    per=[sum(v*v for v in A[k::4]) for k in range(4)]
    assert per==[2473]*4
    trace=4*31*7*512*per[0]
    assert trace<=1100000000
    raw=high=low=overflow=0
    for j,w in enumerate(W):
        for z,count in four(j):
            a,b=split(z)
            raw+=512*w*count*z*z
            low+=512*w*count*a*a
            high+=512*w*count*b*b
            overflow+=512*count*int(z< -528 or z>495)
    den=2**516
    assert raw==trace*den
    assert ceil(F(low,den))<=9810000
    t=850000
    cap=ceil(F(trace+114688*256+2*(isqrt(trace*114688*256)+1),1024))
    fail=F(overflow,den)
    forced=(F(high,den)-t)/(cap-t)-fail
    low_event=1-F(low,den*11000000)-fail
    assert trace>1024*t+11000000+2*(isqrt(1024*t*11000000)+1)
    return dict(max_centered=peak,position_energy=sum(per)*4,trace=trace,offdiag=0,
        low_mean_upper=ceil(F(low,den)),high_mean_floor=high//den,high_cap=cap,
        overflow_upper_ppm=ceil(10**6*fail),first_high_lower_ppm=int(10**6*forced),
        first_low_and_high_lower_ppm=int(10**6*low_event))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print(json.dumps(report(),indent=1))
