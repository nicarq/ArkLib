"""A single logical vector shared across at most two physical rows."""
from fractions import Fraction as F
from math import factorial
import packed
import tails as t

def low():
    u=F(9,1000)
    cap=17800000
    h=[t.tail.exp_upper(u*min(j,32-j)**2) for j in range(32)]
    grid=max(sum(h[::step])*step/32 for step in (1,2,4))
    large=sum(h)/32*(1+16*t.R**12)
    worst=F(0)
    arg=None
    for n in (2,4,6,8,10):
        for threes in range(n+1):
            if n==2 and threes:continue
            d=[1]+[0]*31
            for g in [3]*threes+[1]*(n-threes):
                d=[sum(d[(j-g*x)%32] for x in range(-8,8)) for j in range(32)]
            for delta in range(n+2*threes+1):
                ex=sum(d[j]*h[(j+delta)%32] for j in range(32))/16**n
                if ex>worst:worst=ex;arg=[n,threes,delta]
    factor=max(grid,large,worst)
    y=u*cap/(512*224)
    lower=sum(y**j/factorial(j) for j in range(50))
    cost=t.tail.up(factor/lower)**512
    assert t.bits(cost)>=210
    return dict(threshold=cap,uniform_bits=t.bits(cost),odd_max=arg,
        upper_millionths=[-(-10**6*v//1) for v in (grid,large,worst)])

def high(r):
    tr=4*512*128*31*r*r
    op=4*31**2*r*r
    x=155
    W=r*r*626000000
    def sq_up(y):
        from math import isqrt
        return isqrt(y)+1
    norm=(tr+2*sq_up(tr*op*x)+2*op*x)*85
    shift=16384*op
    assert (sq_up(norm)+2*sq_up(shift))**2<=4*W
    return W

def charge(U,W):
    from math import isqrt
    return (U+W+2*isqrt(U*W)+2+1023)//1024

def row_case(r,U,W,miss=None):
    H=charge(U,W)
    per=128*(6*256+4)*7//4
    assert per==344960
    image=8*per if miss is None else 1120000
    used=U+H+r*(image+per)+49152+(0 if miss is None else miss*3072)
    assert used<=24200000,(r,U,W,H,used)
    return dict(rows=r,low=U,raw=W,high=H,missing=miss,total=used)

def examples():
    a=low()
    ans=[row_case(1,a['threshold'],high(1)),row_case(2,a['threshold'],high(2),160),
         row_case(2,16000000,1100000000),row_case(4,16000000,1100000000,300),row_case(5,15700000,850000000,12),
         row_case(6,12500000,1100000000,480),row_case(7,12500000,1100000000,24),
         row_case(8,11000000,1100000000,40)]
    assert sum(F(155)**k/factorial(k) for k in range(500))>2**223
    assert (F(2**32,t.Q)**32768)<2 and F(1009,1000)*F(2**32,t.Q)**32768<2
    assert (9*(210-1)-6)//10>=187
    assert (9*(219-4-1)-6)//10>=192
    assert 3*224*64==43008
    return dict(low=a,rows=ans)

if __name__=='__main__': print(examples())
