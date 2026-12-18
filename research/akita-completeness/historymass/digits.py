"""Squared Fourier bias of an unselected low L3 digit at a covered physical cell."""
from fractions import Fraction as F
from math import ceil, comb
from law import Q

CELLS = 1008
WEIGHT = 224
HALF = F(1, 2)
BASE = 10000
TOTAL = 1 << 98
RHO = F(Q, Q-99*1280)
SIGMA = F(1009, 1000)
DOUBLE = F(16, 25)


def terms(a, parity=False):
    e = int(parity)
    singleton = {(0,0): 1, (1,0): a, (0,1): a, (1,1): 1 if parity else HALF}
    pair = {(0,0): 1, (1,0): 2*a*a, (0,1): 2*a*a, (1,1): 4 if parity else 1,
            (2,0): e, (0,2): e, (1,2): 2*a*DOUBLE, (2,1): 2*a*DOUBLE,
            (2,2): 1 if parity else (F(1,4) if a else HALF)}
    return singleton, pair


def coefficient(a, parity):
    result = {(0,0): 1}
    for block, copies in zip(terms(a, parity), [32, 48]):
        poly = [(x,y,int(v*BASE)) for (x,y),v in block.items() if v]
        assert all(v*BASE == int(v*BASE) for v in block.values())
        for _ in range(copies):
            new = {}
            for (u,v), weight in result.items():
                for x,y,w in poly:
                    if x+u <= 31 and y+v <= 31:
                        key = x+u, y+v
                        new[key] = new.get(key, 0) + weight*w
            result = new
    return F(result[31,31], BASE**80 * TOTAL**2)


def upper():
    assert TOTAL < comb(128,31) < 2*TOTAL
    for j,c in [(1, DOUBLE), (3, F(22,100))]:
        x = F(314*j, 3200)
        assert c*16*(x-x**3/6) >= 1
    classes = [(2,DOUBLE,False),(14,F(22,100),False),(14,F(0),False),(1,F(0),True)]
    return [coefficient(a, p) for _,a,p in classes]


def report():
    first, other, even, parity = upper()
    print("upper mean squared coefficient times 2^100", *[ceil(v*2**100)
          for v in (first,other,even,parity)])
    assert max(other, even, parity) <= first
    variation = (2*first + 14*other+14*even+parity)/4
    scale = SIGMA*RHO
    for tv in [F(1, 1000),F(1, 100), F(1, 40)]:
        value = scale*CELLS*128*variation/tv**2 + F(1, 2**91)
        print("TV", tv, "any covered address above, upper per trillion", ceil(10**12*value))
    for slack in [64, 256, 1024, 4096, 16384]:
        loss = scale*512*CELLS*(WEIGHT*F(341,2))**2*first/slack**2 + F(1, 2**91)
        print("covered mean energy excess", slack, "upper per trillion", ceil(loss*10**12))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    report()
