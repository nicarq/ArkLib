from fractions import Fraction as F
from functools import lru_cache
from math import ceil,comb
from pathlib import Path
import sys

from digit_bound import Q,LIMIT

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"columns"))
from budget import ANY,SCALE,BASE,geometry,losses,certify_steps,ideal_bits,bits

ORDER = 6
SHIFT = 200000
ROWS = 30
CELLS = 8
NOISE = 21000**2
RESIDUAL = 14000**2
JOINT = 35000**2
BIAS = F(9,Q**4)

def add_moments(a,b):
    assert len(a)==len(b)
    return tuple(sum(comb(k,j)*a[j]*b[k-j] for j in range(k+1)) for k in range(len(a)))

@lru_cache(None)
def copies(v,n):
    if n==0:
        return (1,)+(0,)*(len(v)-1)
    if n==1:
        return v
    half = copies(v,n//2)
    both = add_moments(half,half)
    return add_moments(v,both) if n%2 else both

def ideal_cell():
    mean = F(43,2)
    x = tuple(sum((a*a-mean)**p for a in range(-8,8))/16 for p in range(2*ORDER+1))
    y = tuple(c*2**p for p,c in enumerate(x))
    v = add_moments(copies(x,32),copies(y,96))
    assert v[:3]==(1,0,157352)
    return v[::2]

def shifted_sixth(m):
    return sum(comb(ORDER,j)*v*(-CELLS*SHIFT)**(ORDER-j) for j,v in enumerate(m))

def prices():
    expected = shifted_sixth(copies(ideal_cell(),CELLS))
    assert expected>0
    fourier = (CELLS*((224*LIMIT)**2+SHIFT))**ORDER
    threshold = (F(NOISE,ROWS)-CELLS*SHIFT)**ORDER
    assert NOISE>ROWS*CELLS*SHIFT
    grid = F(2**32,Q)**128*expected/threshold
    error = BIAS*fourier/threshold
    return grid,error

def bounds():
    grid,error = prices()
    opening = grid+error
    assert opening<F(1,2**21)
    _,_,rate,_,low,images = losses(ANY)
    assert F(5,2)*RESIDUAL+F(5,3)*NOISE==JOINT
    _,cap = geometry(ANY)
    assert 14000+224*(64-F(43,2))<31622
    for t in (0,1):
        assert BASE[t]+cap+23520<=certify_steps(ANY,t)[2]
    rate += F(ANY.beta*(JOINT-ANY.limit),SCALE)
    assert rate<F(974,1000)
    retry = rate**4096
    assert ideal_bits(low+images,retry)>=21
    slack = F(1,2**20)-opening-retry
    assert slack>0 and F(1009,1000)**10*64*(low+images)**9<slack**10
    return [bits(BIAS),bits(grid),bits(error),bits(opening),RESIDUAL,NOISE,JOINT,
            ceil(rate*10**6),bits(retry),ideal_bits(low+images,retry),20]

if __name__=="__main__":
    print("bias_bits\tgrid_bits\tfourier_bits\topening_bits\tresidual\tnoise\tjoint\tproposal_ppm\tretry_bits\tprior_bits\tcombined_bits")
    print(*bounds(),sep="\t")
