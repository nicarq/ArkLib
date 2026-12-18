"""The last of the six exterior tests, including its physical positions."""
from functools import cache
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"historymass"))
import columns as c

R = 51500
MU = c.CENTER
S = 10**6
K = 2064*807068878
REQUIRED = {10*b+i for b in (12,13,*range(16,23)) for i in range(10)}
QUOTAS = {**dict.fromkeys((0,3,*range(23,29)), 3), **dict.fromkeys((1,2,4,5,10,11), 2)}
OPTIONAL = {10*b+i for b in QUOTAS for i in range(10)}
FIXED = REQUIRED | {
    0,1,2,12,13,20,21,30,38,39,40,41,50,51,106,107,113,116,
    230,236,237,245,246,247,250,251,252,260,261,262,270,271,272,280,281,282
}


def slots(j):
    return tuple((i-3312)//8 for i in range(j,6144,512) if 3312<=i<5712)


def shape(j, adaptive):
    positions = set(slots(j))
    lo = len(positions & (REQUIRED if adaptive else FIXED))
    hi = lo+len(positions & OPTIONAL) if adaptive else lo
    opening = 14336 if 96<=j<120 else MU if j<240 else 0
    u = 19264+1070+224*(80<=j<272)+opening+MU*len(positions)
    return u,len(positions),lo,hi


@cache
def price(m, energy):
    return c.residual(R, m, energy-MU*m)


def ceildiv(a,b):
    return -(-a//b)


def verify():
    assert __debug__ and c.ceiling_at(R)*2064 == K
    assert len(REQUIRED)==90 and len(FIXED)==126 and REQUIRED<=FIXED<=REQUIRED|OPTIONAL
    for b,n in QUOTAS.items():
        assert sum(i//10==b for i in FIXED)==n
    for adaptive in (False, True):
        for j in range(512):
            u,t,d,h = shape(j,adaptive)
            assert 1<=d<=h<=4 and h<=t<=5 and t==len(slots(j)) and d<t
            assert 7*14336-20334-MU<=76000
    assert sorted(i for j in range(512) for i in slots(j))==[i//8 for i in range(2400)]
    assert 2064==512*6-8*len(FIXED)
    assert [r for r,v,p in c.PLANS]==sorted(r for r,v,p in c.PLANS) and c.PLANS[-1][0]==R
