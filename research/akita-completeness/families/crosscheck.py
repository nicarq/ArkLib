import csv
import sys
from fractions import Fraction as F
from math import comb, factorial, isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"variance"))
import verify as earlier
from integrate import digest, square_cdf, LIMIT, Q, GRID, DEN

def upper(x):
    return -(-x.numerator//x.denominator)

def root(x,k):
    n=upper(x)
    for _ in range(k.bit_length()-1):
        n=isqrt(n-1)+1 if n else 0
    assert n**k>=x and (n==0 or (n-1)**k<x)
    return n

def raw(n,data):
    u,t,k,cut,v,w=data
    cdf=square_cdf(n)
    aa=[0]*9
    b=bb=0
    for x in range(50*((u+49)//50),u+len(cdf)+49,50):
        d=x-u
        count=cdf[min(len(cdf)-1,d)]-(cdf[d-50] if d>=50 else 0)
        if not count:
            continue
        a,slope=earlier.price(x,t,k,cut)
        penalty=(slope*(DEN*v+k*w)+GRID-1)//GRID
        for i in range(9):
            aa[i]+=a**i*count
        b+=penalty*count
        bb+=penalty**2*count
    assert aa[0]==1<<(512*n)
    return aa,b,bb

def read(file):
    with open(file) as f:
        return {r["case"]:r for r in csv.DictReader(f,delimiter="\t")}

def check(name,p,r):
    path=name+".prices"
    assert digest(path)==p["prices_sha256"]
    lines=Path(path).read_text().splitlines()
    assert len(lines)==512
    center=sd=0
    terms={2:0,4:0,8:0}
    means=[F(0),F(0)]
    radii=[0,0]
    for g in range(64):
        indices=[s for s in range(3312,5712,8) if s%512==g*8]
        n=len(indices)
        d=F(Q,Q-99*128*n)
        assert F(2**32,Q)**(128*n)<=d
        total=1<<(512*n)
        base=0
        variances=[0,0]
        poly=[1]+[0]*8
        for j in range(8*g,8*g+8):
            col,count,_,*choice=lines[j].split()
            assert (int(col),int(count))==(j,n)
            a,b,bb=raw(n,list(map(int,choice)))
            base+=a[1]//total
            for i,(z,z2) in enumerate([(a[1],a[2]),(b,bb)]):
                means[i]+=F(z,total)
                variances[i]+=z2*total-z*z
            coeff=[a[k]*(factorial(8)//factorial(k)) for k in range(9)]
            poly=[sum(poly[i]*coeff[k-i] for i in range(k+1)) for k in range(9)]
        for i in range(2):
            radii[i]+=root((d-1)*variances[i]/total**2,2)
        sd+=root(d*variances[1]/total**2,2)
        center+=base
        unscaled=[v*factorial(k)//(factorial(8)**8) for k,v in enumerate(poly)]
        assert unscaled[0]==total**8
        for k in terms:
            centered=sum(comb(k,i)*(-base)**(k-i)*unscaled[i] for i in range(k+1))
            assert centered>=0
            terms[k]+=root(d*centered/unscaled[0],k)
    a,b=[upper(x)+u for x,u in zip(means,radii)]
    assert (a,b)==(int(p["a_hi"]),int(p["b_hi"]))
    assert (center,sd,*terms.values())==tuple(int(r[k]) for k in
           ["center","penalty_sd","norm2","norm4","norm8"])
    h=LIMIT-center
    x,y,z=terms.values()
    delta=max(0,a-center)
    first=F(200,199*h**3)*(b*(h*h+h*delta+2*x*x)+sd*(x*h+2*y*y))+F(y,h)**4
    g=h**4+h**3*delta+x*x*h*h+x*y*y*h+2*y**4
    t=x*h**3+y*y*h*h+y*z*z*h+2*z**4
    second=F(200*(b*g+sd*t),199*h**5)+2*F(z,h)**8
    tail=F(199,200)**4096
    for result,key in [(first,"four_ppm"),(second,"eight_ppm")]:
        assert upper(10**6*(result+tail))==int(r[key])<10000

if __name__=="__main__":
    prices=read(HERE/"prices.tsv")
    bounds=read(HERE/"marginals.tsv")
    assert set(prices)==set(bounds)=={"field","constant","alternating"}
    for name in prices:
        check(name,prices[name],bounds[name])
        print(name,"matched all group moments and both final bounds")
    print("Rechecked",earlier.verify_curve.cache_info().misses,"price steps with rational tangents.")
