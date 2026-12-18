from fractions import Fraction as F
from math import comb, factorial

Q = 2**32-99
K = 48
RATE = F(207,65536)
RADIUS = 72
BOOST = 2048


def fold(left, right):
    return [sum(comb(i,j)*left[j]*right[i-j] for j in range(i+1)) for i in range(K+1)]


def repeat(moments, count):
    if count == 1:
        return moments
    half = repeat(moments, count//2)
    doubled = fold(half,half)
    return fold(doubled,moments) if count % 2 else doubled


def terms():
    def single(weight):
        return [sum((weight*(2*i*i-43))**k for i in range(-8,8)) for k in range(K+1)]

    row = fold(repeat(single(1),256),repeat(single(2),768))
    assert row[0] == 16**1024 and row[1] == 0
    return [F(v,row[0])*(RATE/2)**k/factorial(k) for k,v in enumerate(row)]


def certificate():
    assert (256+2*768)*43 == 2*38528
    assert RATE*(427000-10*38528) > 131
    assert F(27183,10000)**RADIUS*factorial(K) < BOOST*RADIUS**K
    t = terms()
    polynomial = sum(t)+BOOST*t[K]
    large = 10*t[K]*factorial(K)/RADIUS**K
    density = F(2**32,Q)**1280
    assert F(27182,10000)**10 > 22000 and 22000**13*27 > 6*10**57
    assert density < F(1001,1000)
    threshold = 6*10**56
    main = polynomial**10/F(threshold)
    assert 630 < polynomial < 631
    assert large < F(1,2**104)
    assert density*(main+large) < F(1,2**95)
    assert F(1001,1000)*(F(631**10,threshold)+F(1,2**104)) < F(1,2**95)
    return density*(main+large)


if __name__ == "__main__":
    certificate()
    print("48 moments, 256 weight-one digits, 768 weight-two digits, mean 38528")
    print("polynomial expectation under 631, ten large-row terms under 2^-104")
    print("after field density, joint tail for 427000 below 2^-95")
