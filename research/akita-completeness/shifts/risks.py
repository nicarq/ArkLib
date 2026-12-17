from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

from window_rows import N,Q

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"retained"))
from charges import combined,bits,prices

def window(width):
    dimension = width-1+256
    degree = comb(N-256,width-1)
    assert dimension<N
    return F(2**33,Q)**256*F(degree,8**(N-dimension))

def levels():
    edge = window(1024)
    empty = F(2**33,Q)**512/F(8**2048)
    uniform = 109*(empty+F(1,2**5000))+2*8*edge
    one = F(2**32,Q)**1024*comb(64,32)*F(1,16**(4*32))
    affine = 218*one
    gaps = 872*F(1,Q**256)
    extra = uniform+affine+gaps
    assert bits(edge)==290 and bits(empty)>=5631
    assert bits(one)>=451 and bits(extra)>=286
    assert F(2**32,Q)**2048<F(10001,10000)
    assert all((F(2**33,Q)**256*8**(j+256+w-1-j)/8**N)*comb(1792,w-1)==window(w)
               for w in (128,640,1024) for j in (0,w//2,w-1))
    return edge,empty,uniform,one,affine,extra

def report():
    values = levels()
    print("quantity\tnegative_log2_floor")
    for name,u in zip(("edge_half","inactive","window_union","affine_one","affine_union","all_new"),values):
        print(name,bits(u),sep="\t")
    ((_,low,images,cutoff,r),(_,other,more,same,s)),previous = combined()
    assert previous[-1]==896324 and cutoff==same
    uniform = low+images+other+more-cutoff+values[-1]
    ratio = 8*comb(2**23,3)*F(Q,2**64)**3
    total = F(1009,1000)*(4*uniform+ratio)+sum(prices())+max(r,s)
    assert total<F(896324,10**12)<F(1,2**20)
    print("all_transferred_extras",bits(4*F(1009,1000)*values[-1]),sep="\t")
    print("combined",bits(total),sep="\t")

if __name__=="__main__":
    report()
