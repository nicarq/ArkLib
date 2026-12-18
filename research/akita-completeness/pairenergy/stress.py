from fractions import Fraction as F
from itertools import product
from math import comb,factorial,prod
from cell_moments import law,log_coefficients,multiply,low,SPECTRAL
from periodic import BALL
import sys
from cell_moments import ROOT
sys.path.insert(0,str(ROOT/"rotloss"))
from cases import rank,Q


def coefficients():
    for m in SPECTRAL:
        for t in (F(1,2),F(3,7),F(29,3)):
            logs = [0]+[sum(x*t**i for i,x in enumerate(row)) for row in log_coefficients(m)]
            sums = [1]
            for k in range(1,5):
                sums.append(sum(i*logs[i]*sums[k-i] for i in range(1,k+1))/k)
            assert sums==law(m,t)
            whole = multiply(law(m,2*t),law(m,0))
            half = multiply(law(m,t),law(m,t))
            assert all(x>=y for x,y in zip(whole,half,strict=True)) and whole[4]>half[4]
        central = law(m,0)
        for k in range(5):
            assert central[k]==F(prod(range(m,m+2*k)),factorial(k))
    print("Reconstructed all Gaussian moment polynomials at three nonintegral shifts.")


def digits(z):
    out = []
    for _ in range(6):
        x = (z+4)%8-4
        out.append(x)
        z = (z-x)//8
    assert z==0
    return out


def rank_controls():
    a = pow(2,(Q-1)//4,Q)
    assert a*a%Q==Q-1
    for values,expected in (([0]*5,0),([4161]*5,0),([1]*5,2),([1,0,0,0,0],14)):
        vec = [0]*(30*2048)
        vec[::2048] = [d for z in values for d in digits(z)]
        assert [rank(vec,u) for u in (a,Q-a)]==[expected,expected]
    for z in range(-149796,112348):
        a,b,c,d,e,f=digits(z)
        assert z==a+8*b+64*c+512*d+4096*e+32768*f
        if a==c==e and b==d==f:
            assert z%4161==0
    print("Both factors attain ranks zero, two and fourteen. Checked all 262144 radix-eight lifts.")


def spacing():
    counts = [1]+[0]*7
    for weight in [1]*31+[2]*10:
        for i in range(7,weight-1,-1):
            counts[i]+=counts[i-weight]
    assert sum(counts)==BALL and BALL!=sum(comb(41,i) for i in range(8))
    seen=0
    for x in product(range(-2,3),repeat=5):
        if min(x)==max(x):
            continue
        y=[sum(64**j*x[(3*i+j)%5] for j in range(3)) for i in range(5)]
        assert max(y)-min(y)>=4031*(max(x)-min(x))
        seen+=1
    assert seen==3120
    print("Weighted radius-seven count",BALL,"nonconstant spread checks",seen)


def response():
    for z in range(-13640,13641):
        x=low(z)
        y=low((z-x)//16)
        h=(z-x-16*y)//256
        assert z==x+16*y+256*h and 126976*h*h<=3*z*z+83776
        assert abs(y)<6 or abs((z+128)%256-128)>=16*abs(y)-8
    print("Checked all 27281 prospective scalar responses.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    coefficients()
    rank_controls()
    spacing()
    response()
