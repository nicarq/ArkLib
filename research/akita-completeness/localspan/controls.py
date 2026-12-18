from itertools import product
from math import gcd

P = 7


def lines(n):
    for j in range(n):
        for rest in product(range(P),repeat=n-1-j):
            yield j*(0,)+(1,)+rest


def rank(rows):
    work = [list(row) for row in rows]
    k = 0
    for j in range(len(work[0])):
        i = next((i for i in range(k,len(work)) if work[i][j]%P),None)
        if i is None:
            continue
        work[k],work[i] = work[i],work[k]
        scale = pow(work[k][j],-1,P)
        for i in range(k+1,len(work)):
            if work[i][j]:
                d = work[i][j]*scale
                work[i]=[(x-d*y)%P for x,y in zip(work[i],work[k],strict=True)]
        k+=1
    return k


def cyclic():
    period,step,columns,count=6,4,6,3
    roots=[x for x in range(P) if pow(x,period,P)==1]
    vectors={x:tuple(pow(x,j,P) for j in range(columns)) for x in roots}
    assert len(roots)==period
    assert columns-1>(count-1)*gcd(step,period)
    tests=0
    for line in lines(columns):
        basis=[line]
        selected={}
        for x in roots:
            if rank(basis+[vectors[x]])==len(basis):
                continue
            basis.append(vectors[x])
            selected.setdefault(pow(x,step,P),x)
        assert len(basis)==columns and len(selected)==count
        word=[sum(pow(x,j,P) for x in selected.values())%P for j in range(period)]
        matrix=[[word[(1+step*r+j)%period] for j in range(columns)] for r in range(count)]
        assert rank([line]+matrix)==count+1
        tests+=1
    assert tests==(P**columns-1)//(P-1)
    for word in product(range(P),repeat=3):
        assert rank([[word[(1+3*r+j)%3] for j in range(3)] for r in range(2)])<=1
    print("Earlier lines with three independent shifts",tests,"collapsed controls",P**3)


def dependent():
    planes=[tuple((x>>i&1)+2*(y>>i&1) for i in range(3))
            for x,y in product(range(P),repeat=2)]
    assert len(set(planes))==P**2
    assert [a for a,b,c in planes if b==c==3]==[0]
    maximum={1:0,2:0}
    tests=0
    for u,v,w,r,s,t in lines(6):
        d=2 if u or v or w else 1 if r or s else 0
        hits=sum((u*a*a+v*a*b+w*b*b+r*a+s*b+t)%P==0 for a,b,c in planes)
        assert hits<=d*4**2
        if d:
            maximum[d]=max(maximum[d],hits)
        tests+=1
    assert maximum=={1:16,2:28}
    print("Dependent planes, projective polynomials",tests,"max linear and quadratic zeros",
          maximum[1],maximum[2],"of",P**2,"one singleton bucket")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    cyclic()
    dependent()
