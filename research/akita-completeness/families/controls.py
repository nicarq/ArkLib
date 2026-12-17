from fractions import Fraction as F
from itertools import product
from math import prod

def coupling(p,q):
    shared=[min(x,y) for x,y in zip(p,q,strict=True)]
    t=1-sum(shared)
    assert t==sum(abs(x-y) for x,y in zip(p,q))/2
    result=[]
    for i,a in enumerate(p):
        def mass(j,b):
            joint=shared[i] if i==j else 0
            if t:
                joint+=(a-shared[i])*(b-shared[j])/t
            return joint/a if a else b
        row=[mass(j,b) for j,b in enumerate(q)]
        assert sum(row)==1 and min(row)>=0
        result.append(row)
    assert [sum(a*row[j] for a,row in zip(p,result)) for j in range(len(q))]==q
    return result,t

def paired():
    target=[F(1,3)]*3
    for a in range(5):
        for b in range(5-a):
            p=[F(a,4),F(b,4),F(4-a-b,4)]
            kernels=[coupling(p,q) for q in (target,list(reversed(p)),p)]
            mismatch=[F(0)]*3
            any_change=F(0)
            for base in range(3):
                for y in product(range(3),repeat=3):
                    mass=p[base]*prod(kernel[base][j] for (kernel,_),j in zip(kernels,y))
                    for i in range(3):
                        mismatch[i]+=mass*(base!=y[i])
                    any_change+=mass*any(j!=base for j in y)
            assert mismatch==[t for _,t in kernels]
            assert max(mismatch)<=any_change<=sum(mismatch)

def envelopes():
    for i,j in product(range(-60,41),range(16)):
        x,y=F(i,15),F(j,200)
        p=min(1,y/(1-x)) if x<1 else 1
        assert (1-x)*p<=y
        assert p<=y*(1+x+2*x*x)+x**4
        assert p<=y*(1+x+x**2+x**3+2*x**4)+2*x**8
    assert 1+(-2)+(-2)**2+(-2)**3<0

def geometry():
    spans=[(16,256,880),(256,640,440)]
    for low,high,gap in spans:
        for h in range(low,high):
            k=h+gap
            assert 640<=k<1408 and h%440==k%440
            for j in range(8):
                for width,period in [(88,8),(11,8)]:
                    left,right=(8*h+j),(8*k+j)
                    assert left%(width*period)==right%(width*period)
                    assert right<11*1024
    for i in [*range(16,40),*range(128,138)]:
        j=i+(120 if i<40 else 30)
        assert i%30==j%30 and j+88<256
        assert i//128==(i+88)//128 and j//128==(j+88)//128

def translate(x,k):
    return [(-1 if j<k else 1)*x[(j-k)%len(x)]%5 for j in range(len(x))]

def rank(rows):
    pivots={}
    for row in rows:
        v=row[:]
        for j in range(len(v)):
            if not v[j]:
                continue
            if j in pivots:
                v=[(a-v[j]*b)%5 for a,b in zip(v,pivots[j])]
            else:
                pivots[j]=[x*pow(v[j],-1,5)%5 for x in v]
                break
    return len(pivots)

def completion():
    unit=[1,0,0,0]
    for w in product(range(5),repeat=4):
        rows=[translate(v,i) for v in (unit,w) for i in range(3)]
        assert rank(rows)==3+rank([row[-1:] for row in rows[3:]])
    assert rank([unit,translate(unit,1),translate(unit,2)])==3

if __name__=="__main__":
    geometry()
    completion()
    envelopes()
    paired()
    print("Checked paired addresses, 625 short-shift systems, both price envelopes and coupled marginals.")
