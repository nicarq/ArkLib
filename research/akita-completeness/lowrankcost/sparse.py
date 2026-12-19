from itertools import combinations
from math import comb
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"reference"))
from model import correct


def support(start):
    entries=[]
    for t in range(9):
        r=start+t
        i=(256*r-16768+24*t+10)//11
        k=16768+11*i-256*r
        entries.append((i,k))
    return entries


def fixture():
    correct(Path("model/moving/points.hpp"),"2540b95841e65ff658d65e43a61261bd249dd9d8031b68dc9b51f8da308365bb",
            "entries.size()==56","entries.size()==9")
    for j in (9,2559):
        Path(f"root.{j}").write_text("".join(f"{i} {j} 1\n" for i,k in support(68)))


def verify():
    q=2**32-99
    for x in range(68,101,8):
        S=support(x)
        assert len(set(i for i,k in S))==9 and all(0<=i<1024 for i,k in S)
        assert all(0<=k and k+11<=256 for i,k in S)
        assert all(abs(k-l)>=11 for (i,k),(j,l) in combinations(S,2))
        assert all(16768+11*i==256*(x+t)+k for t,(i,k) in enumerate(S))
        print(x,"image indices",*(i for i,k in S))
    assert 128**4<q//2
    assert sum(comb(9,s)*s for s in range(1,5))==837
    assert 1009*2*5*837*8**(10*256)*2**498 < 1000*q**256
    assert 1009*2*9*8**(10*256)*2**507 < 1000*q**256
    assert 1009*2*9*8**(2048*9)*2**10235 < 1000*q**2048
    print("private-slot exception below 2^-498, one shared nine-row test below 2^-507")
    print("nine separated images and arbitrary coefficients below 2^-10235")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    if sys.argv[1:]==["fixture"]:
        fixture()
    else:
        verify()
