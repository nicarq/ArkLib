from itertools import combinations, product
from math import comb, gcd
from moments import Q, FIRST_PASS, MAX_C, GAP, F


def coordinates(rows):
    chosen=[(16768-256*r)%11 for r in rows]
    assert len(set(chosen))==len(rows)
    image=set()
    for a,r in enumerate(rows):
        ix=[]
        for b,j in enumerate(chosen):
            i,u=divmod(256*r+j-16768,11)
            assert 0<=i<1024 and (u==0)==(a==b)
            ix.append(i)
        assert len(set(ix))<=2
        image.update(ix)
    assert len(image)<=2*len(rows)
    pivots = [(256*r+j-16768)//11 for r,j in zip(rows,chosen,strict=True)]
    assert len(set(pivots))==len(rows)
    for family in (lambda i: (i,1),lambda i:(int(i%128>=59),1),
                   lambda i: ((i//128)%3,(-1,1,2)[(i//128)%3])):
        assert sum(abs(a) for _,a in set(map(family,pivots)))<=4
        assert sum(abs(a) for _,a in set(map(family,image.difference(pivots))))<=8
    return image


def coverage():
    rows_seen=set()
    minors=0
    for b in range(24,29):
        window=range(8*b-124,8*b-115)
        for k in range(1,5):
            for rows in combinations(window,k):
                rows_seen.update(coordinates(rows))
                minors+=1
    assert minors==5*sum(comb(9,k) for k in range(1,5))==1275
    assert 2*sum(128**i for i in range(5))<Q//2
    assert 1408+1023<2559
    for k in range(1,1025):
        tags={1408+i%k for i in range(1024)}
        assert len(tags)==k and min(tags)>255 and max(tags)<2559
    print("local minors per field",minors,"root rows in their first strips",len(rows_seen))
    print("tagged families",1024,"three integer slope tests per minor")
    return minors*2*4


def exponent_bounds(count):
    a=1+7*(2**29+8**7)+65536*257
    b=1+4*(2**29+1)+8*257
    assert a==3789619201
    limits=[("shared slope",a,32),("small integer",b,242),
            ("signed classes",Q-819986333,64),("independent classes",8**10,498)]
    for name,num,bits in limits:
        prob=FIRST_PASS*count*F(num,Q)**256
        assert prob<F(1,2**bits)
        assert prob*MAX_C**2/GAP<F(18,10**8)
        print(name,"run or slice count",num,"reached exception below 2^-",bits,sep=" ")
    assert (2**32)%8**8==0 and 2**32//8**8==256


def periodic():
    assert pow(Q,5,11)==1 and Q%11!=1
    assert 983270775**2%Q==Q-1
    assert 88**2*16<=1549*80 and 1549**40<Q**20
    for p in (1,2,4,8):
        assert 11*p<=256 and gcd(256,11*p)==p
        assert len({(256*i)%(11*p) for i in range(9)})==9
    assert 1009*8**(8*2048)*2**16383<1000*Q**2048
    print("periods 1 2 4 8, common reached exception below 2^-16383")


def digits(x,q=4093):
    x=(x+q//2)%q-q//2
    values=[]
    for _ in range(5):
        d=(x+4)%8-4
        values.append(d)
        x=(x-d)//8
    assert not x
    return values


def runs():
    q=4093
    tested=0
    for v in [(2,1,0),(-1,0,2),(0,-1,0),(1,0,-1)]:
        a=sum(8**i*d for i,d in enumerate(v))
        for c in (0,31,2031):
            images=[digits(a*y+c) for y in range(q)]
            bad=sum(any(u-t!=d for u,t,d in zip(images[y+1],images[y],v+(0,0),strict=True))
                    for y in range(q-1))
            assert bad<=sum(map(abs,v))*512+abs(a)
            outside=sum(images[y][3:]!=images[y+1][3:] for y in range(q-1))
            assert outside<=abs(a)*(4096//8**3+1)
            tested+=q-1
    print("adjacent moves in a smaller prime alphabet",tested)
    for a,b in product(range(-7,8),repeat=2):
        if (a,b)!=(0,0):
            assert all((a+sgn*983270775*b)%Q for sgn in (-1,1))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    exponent_bounds(coverage())
    periodic()
    runs()
