from fractions import Fraction as F
from math import comb

from energy import K, Q, certificate


def price(d, gain, short, support=K):
    u, w = d-gain,(d-short)//2
    count = comb(128,support)*((Q**support-1)//(Q-1))
    paired = 2*comb(64,support//2)*((Q**(support//2)-1)//(Q-1))
    return F(count*16**u+paired*256**w,Q**2048)


def deficient(atom, defect):
    return atom**256 + 2**255*atom**(7*defect)


def triple_failure():
    raw_kernel = 1+sum(F(Q**(192-d+3*(d+1)),Q**(256+d)) for d in range(192))
    assert raw_kernel/Q**137 < F(1,2**190)
    sign_degree = deficient(F(27,100),32)
    sign_rank = 2**80*F(7,8)**(47*223)
    assert 80-(256+9)//10 == 54
    doubled_rank = 2**80*(10*F(3,4)**209)**7
    three_zeros = 2**80*(10*F(3,4)**256)**3
    doubled_degree = 3*2**(80+264)*(10*F(3,4)**32)**51
    density = F(2**32,Q)**2048
    exception = raw_kernel/Q**137+sign_degree+density*(sign_rank+doubled_rank+three_zeros+doubled_degree)
    assert exception < F(1,2**159)
    raw = (506,440)
    sign = (min(34+2*255,256+224), min(34+2*191,192+224))
    doubled = (min(48+2*246,247+224), min(48+2*182,183+224))
    gains = tuple(a+b+c for a,b,c in zip(raw,sign,doubled,strict=True))
    assert gains == (1457,1263)
    print("five classes, raw",raw,"sign",sign,"doubling",doubled,"exception under 2^-159")
    return exception


def report():
    cap = F(27,100)
    assert F(4*7**10,Q) < cap
    assert F(4*8**10,Q) > 1
    raw = deficient(F(1,Q),6)
    projected = deficient(cap,64)
    assert raw+projected < F(1,2**400)
    assert 255-5 == 250 and 255-63 == 192
    assert (256+250)+(256+192) == 954 and 4*192 == 768
    print("one pair, normalized degrees at least 250 and 192, loss under 2^-400")
    expected = 1+sum(F(Q**(256-d+4*(d+1)), Q**(2*(256+d))) for d in range(256))
    assert expected/Q**9 < F(1,2**190)
    assert 4*256-8 == 1016 and 1016-4*64 == 760
    print("independent pair, kernel dimension at most eight except below 2^-190")
    triple = triple_failure()+raw
    for m,r,g,h in ((10,8,0,0),(12,6,0,0),(14,2,0,0),
                    (12,7,506,384),(14,3,506,384),
                    (12,8,954,768),(14,4,954,768),
                    (12,8,1016,760),(14,4,1016,760),
                    (14,5,1457,1263)):
        e = 511
        d = m*1024+r*511+e
        risk = price(d,g,h)
        assert risk < F(1,2**130)
        print("m,r,e", m,r,e, "dimensions",d-g,(d-h)//2, "risk below 2^-130")
    assert price(17402,1457,1263)*(Q-1) > F(1,2**110)
    assert price(16891,954,768,128) > 1
    assert price(16891,954,0) > 1
    assert price(16891,511,511) > 1
    assert price(14*1024+6*511+511,1457,1263) > 1
    print("full-output, missing short space, equal weights and sixth class controls fail")
    base = F(1,2**128)+10*(F(1,2**130)+F(1,2**190))
    assert base < F(1,2**126)
    extended = F(1,2**128)+10*(F(1,2**130)+triple)
    assert extended < F(1,2**126)
    total = F(1009,1000)*(max(base,extended)+certificate())
    assert total < F(1,2**94)
    assert total+F(1,2**90) < F(1,2**89)
    print("ten-row exceptions below 2^-126 including the five-class test")
    print("joint with reach, ten-image tail under 2^-94, 136-image tail under 2^-89")


if __name__ == "__main__":
    report()
