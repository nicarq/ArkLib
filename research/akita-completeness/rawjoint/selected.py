"""Projection counts on two independent rows of the reached flat prefix."""
from math import comb,gcd,isqrt
from fractions import Fraction as F
from collections import Counter
import json
from spectrum import sine,S,pi1
from realized import p
W=[1,2,2,2]*32
A=[i for i,n in enumerate([3,5,5,5,6,7,8,11,14]) for _ in range(n)]
A+=A[::-1]
DEN=1<<258
TARGETS=(752500000,860311425,964638599,996000000,1100000000,1350000000)

def count(c,d=31):
    m=max(map(abs,c))
    n=len(c)
    assert 0<d<=n//2
    step=((comb(n,d)*2**d).bit_length()+7)//8
    state=[1]+[0]*d
    for k,x in enumerate(c):
        for j in range(min(d,k+1),0,-1):
            v=state[j-1]
            state[j]+=(v<<(8*step*(m+x)))+(v<<(8*step*(m-x)))
    packed=state[d].to_bytes((2*m*d+1)*step,'little')
    b=[int.from_bytes(packed[i:i+step],'little') for i in range(0,len(packed),step)]
    assert b==b[::-1] and sum(b)==comb(n,d)*2**d
    return [b[m*d]]+[2*i for i in b[m*d+1:]]

def pairs(law,price,target):
    j=len(law)
    q=z=0
    for i,x in enumerate(law):
        while j and 4906*price[i]+4970*price[j-1]>target:
            j-=1
            q+=law[j]
        z+=x*q
    return z

def direction(a,w):
    s=sum(x*y for x,y in zip(a,w))
    v=[]
    for x,y in zip(a,w):
        v.append(s)
        s-=2*x*y
    g=gcd(*v)
    return [x//g for x in v],F(sum(x*x*y for x,y in zip(a,w)),g*g)

def angular(D=128,n=16):
    c=[]
    for i in range(128):
        z=D*sine(64-i,128)[1]
        x=int(z+F(1,2))
        assert z-F(1,2)<=x<=D*sine(64-i,128)[0]+F(1,2)
        c.append(x if i<=64 else -x)
    L=[1/sine(i,256)[0]**2 for i in (1,3,5)]
    cos=1-(pi1/(2*n))**2/2
    def bound(i):
        f=min(F(961),((2*i+31)/(2*D*cos))**2)
        en=F(7,4*128)*(2*(L[0]-L[2])*f+2*(L[1]-L[2])*961+3968*L[2])+1395
        return min(215264,int(en))
    return c,bound

def ceiling(x):
    return isqrt(x)+int(isqrt(x)**2<x)

def report():
    rows,r=p.run(p.coins())
    assert r['envelope']==279 and len(A)==128
    active=Counter()
    exceptions=[]
    for j in range(512):
        ys=rows[j::512]
        if any(any(y) for i,y in enumerate(ys) if i not in [7,9]):
            exceptions.append(sum(p.exposure_envelope(ys+[(0,)*128]*(12-len(ys)))))
            continue
        assert sum(any(y) for y in ys)<=1
        for i,y in enumerate(ys):
            if any(y):
                assert min(y)==max(y)
                active[i,y[0]]+=1
    assert active=={(7,-8):69,(7,-7):10,(9,-8):70,(9,-7):10}
    assert sorted(exceptions)==[31]*3+[62]*2+[279]
    tail=sum(W)*sum(e**2 for e in exceptions)
    floor_U=224*(139*64+20)
    cap_U=224*(139*64+26*256)
    c,v=direction(A,W)
    law=count(c[:126])
    assert comb(126,31)<1<<98
    n=16
    a,cost=angular(n=n)
    large=count(a)
    prices=[cost(i) for i in range(len(large))]
    assert prices==sorted(prices) and sum(W)*961==215264
    events=[]
    for t in TARGETS:
        mn=pairs(law,[i*i for i in range(len(law))],t*v)
        mx=min(DEN,n*n*pairs(large,prices,t-tail))
        assert 0<mn<=mx<=DEN
        h=(isqrt(t)-ceiling(cap_U))**2//1024
        both=floor_U+(isqrt(t)-ceiling(floor_U))**2//1024
        low=259-mn.bit_length()
        upper=258-mx.bit_length()
        assert mn*2**low>DEN and mx*2**upper<DEN
        events.append(dict(above=t,low_count=mn,upper_count=mx,lower_power=low,
                           upper_power=upper,high_above=h,both_above=both))
    return dict(scale=str(v),exception_cap=tail,min_U=floor_U,max_U=cap_U,
                source=r['sha256'],support_window=126,axes=n,events=events)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('requires assertions')
    print(json.dumps(report(),indent=1))
