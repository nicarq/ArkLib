from fractions import Fraction as F
from itertools import product
from math import ceil
from projected import add, signatures
from quadratic import coefficients, quadratic, quartic, K, N, R, c, verify, SQRT, RATE, SECOND


def encode(row):
    return tuple(sum(1<<i for i,x in enumerate(row) if x%3==k) for k in (1,2))


def test_lines():
    rows = list(product(range(3),repeat=4))
    for x,y in product(rows,repeat=2):
        assert add(encode(x),encode(y))==encode([a+b for a,b in zip(x,y)])
    x,y,u,v = map(encode,((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)))
    a = signatures([x,y])
    assert len(a)==4 and a.isdisjoint(signatures([u,v]))
    assert not a.isdisjoint(signatures([add(x,u),add(y,u)]))
    try:
        signatures([x,x[::-1]])
    except AssertionError:
        return
    raise AssertionError("a dependent pair passed")


def price(m,energy):
    count = 6-m
    z = (6*energy-m*R)/count+50
    if z<=0:
        return 0
    table = c.cover()
    j = min(len(table)-2,int(z//50))
    return min(K+1,ceil(count*(table[j]+(z/50-j)*(table[j+1]-table[j]))))


def test_cover():
    count = 0
    for (_,m,e),(a,b,k,d,f,h) in coefficients().items():
        for x,y,z in product((-752,-1,0,752),(-1301,-1,0,1,10,3784,6123,20000),(-1,0,1)):
            x,y,z = F(x,100),F(y,100),F(z,777)
            cost = F(N,K)*price(m,e+1000*(x+y+z))
            assert cost<=a+b*x+k*y**2+d*x**2+f*y**4+h*z**4
            count += 1
    for l in (-4001,-10,0,2,9,4313):
        for d in (1,7,28):
            for i in range(-752,753):
                x = F(i,100)
                assert l*x-d*x**2<=quadratic(l,d)
                assert abs(l)*x-d*x**4<=quartic(abs(l),0,d)
    return count


def test_tail():
    for p,z in product((0,RATE,2*RATE,1),(0,F(1,3),1,11)):
        assert p*z<=p*SECOND/(2*SQRT)+RATE*p*z*z/(2*SECOND*SQRT)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    verify()
    test_lines()
    test_tail()
    print("6561 ternary sums, dependent control rejected, price boundary points",test_cover())
