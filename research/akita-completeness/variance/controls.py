from fractions import Fraction as F
from itertools import product

from access import certify,contacts
from integrate import Q,control,exterior

def repeated():
    data=bytearray(2*1024*128)
    rows={0:{0:0,1:0}}
    for i in (0,1):
        data[i*1024*128]=1
    gaps,checks=certify(data,rows)
    assert gaps=={(0,10)} and checks==[(0,0,1,0,-1,-1)]
    cols,same,edges=contacts(rows,gaps)
    assert len(same)==56 and len(edges)==64
    stats=[(F(0),F(1 if col else 0)) for col in cols]
    assert control(cols,edges,stats,0)[2]==36
    data[1025*128+127]=1
    gaps,checks=certify(data,rows)
    assert not gaps and checks==[(0,0,1,0,1,1)]
    assert control(cols,contacts(rows,gaps)[2],stats,0)[2]==18
    w=bytearray(12*512*128)
    baseline=exterior(w,cols)
    w[3312*128]=4
    assert exterior(w,cols)==baseline
    w[3320*128]=4
    assert exterior(w,cols)!=baseline

def grids():
    for n in range(6):
        assert F(2**32,Q)**(128*n)<=F(Q,Q-99*128*n)
    assert len({((414+u)%64,u%10) for u in range(300)})==300
    for n in (3,5,8):
        for drop in (1,2):
            d=F(n,n-drop)
            for x in product((0,1,3),repeat=n):
                m=F(sum(x),n)
                v=sum((a-m)**2 for a in x)/n
                f=sum((a-m)**4 for a in x)/n
                y=x[drop:]
                true=F(sum(y),len(y))
                var=sum((a-true)**2 for a in y)/len(y)
                assert (true-m)**2<=(d-1)*v
                assert var+(true-m)**2<=d*v
                assert max(F(0),(2-d)*v-var)**2<=(d-1)*f

def price():
    for p,y,x,m in product(range(9),range(9),range(13),range(8)):
        if (8-x)*p>8*y:
            continue
        r=max(0,x-m)
        assert (8-m)**2*p<=8*((8-m)*y+r*y+r*r)

if __name__=="__main__":
    repeated()
    grids()
    price()
    print("Checked repeated rows, rank recovery, hidden and visible inputs, digit density and the price pole.")
