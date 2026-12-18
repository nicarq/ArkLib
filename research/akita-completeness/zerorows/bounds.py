from fractions import Fraction as F
from math import comb
from geometry import Q, LATE, D1, images


def smoothing():
    assert comb(128,31).bit_length()-1==98
    assert F(17,12)**2 > 2
    assert (2-F(25,169))**2 > 2+F(17,12)
    assert F(1,8)*F(26,5)==F(13,20)
    small=sum(comb(128,i) for i in range(8))
    exception=F(len(LATE)*255*128*small,2**98)
    assert exception < F(1,2**41)
    assert 16**8==2**32
    bias=F(13,20)**88
    assert 16**8*bias<F(1,2**22)
    words=66*256+16*128
    assert words==18944
    density=F(2**32,2**32-99*words)*(1+16**8*bias)**96
    assert F(251,250)*density < F(1003,1000)**2
    print("Support exception below 2^-41, vectors of weight below eight",small)
    print("Lane excess below 2^-22, grid words, second norm factor",words,"1.003")
    return exception


def minimum_bits(r,cols):
    return sum(2 if (8*((256*r+j-16768)%11)+k)%11==10 else 3
               for k in range(8) for j in cols)


def late_tests():
    layouts=sorted(set(images(r) for r in range(512)))
    late_lists=[tuple(x for x in rows if x in LATE) for rows,_ in layouts]
    tests=[("mixed",range(16,256),0,1,6,sum(comb(41,i) for i in range(1,7))),
           ("middle",range(256),8,1,10,len(late_lists)),
           ("raw",range(32,256),60,1,43,1),
           ("unused",range(224,256),0,32,43,1)]
    for a in range(4):
        cut=set(range(16,256))-set(range(64*a+14,64*a+53))
        tests.append(("repair-"+str(a),cut,60,1,43,1))
    costs=[]
    for name,cols,p,loss,s,n in tests:
        rows=late_lists if name=="middle" else [LATE]
        for part in rows:
            seen=set()
            for x in part:
                slots={(256*x+j-16768)//11 for j in cols}
                assert slots.isdisjoint(seen)
                seen.update(slots)
        bits=min(minimum_bits(x,cols) for x in LATE)
        free=loss*256*(bits-24*(p+s-loss))
        margin=free-(4*n*comb(s,loss)).bit_length()
        assert margin>570000
        print(name,"bits, margin",bits,margin)
        costs.append(margin)
    assert min(costs)-17*32768>7000
    assert min(costs)-18*32768<0
    assert min(costs)-42*32768<0
    print("Zero local deficit. Charging 42 missing global directions fails the same count.")
    return F(len(costs),2**min(costs))


def terminal():
    assert {27+i for i in range(11,27)}==set(range(38,54))
    assert {s+i for s in (55,82) for i in range(11,27)}<=set(LATE)
    assert D1<=set(range(32,256))
    assert 28*8==224 and 110-12==98
    assert Q**1000>2**31999
    e=511+2047
    cost=98*2048
    margins=[((16*v-1)*2048-e-3*256)*31999//1000 - b*d
             for v,d,b in ((1,cost//2+e,8),(1,cost+e,4),(2,cost+e,8))]
    assert min(margins)>53000
    assert (15*2048-e-3*256)*32<4*(110*2048+e)
    overhead=e+255+2047+5*511
    assert overhead==7415
    half=F(8*Q**64*2**(overhead+7*2048),Q**768)
    assert half < F(1,2**773) and half*2**2048>1
    print("Three reductions, margins",*margins)
    print("Seven unpaid rows, half failure below 2^-773. An eighth row exceeds the budget.")
    return half+F(1,2**53000)


def selection():
    squares=2*2*3*8
    joint=2*3*8
    early=F(squares,2**128)+F(joint,2**(128*8))
    assert early < F(1,2**121)
    late=late_tests()
    end=terminal()
    masks=smoothing()
    inherited=F(1,2**123)+F(5,2**382)+F(1,2**9999)
    total=F(1009,1000)*(early+late+end+masks+inherited)
    assert total<F(1,2**40)
    print("Loss after first-passing transfer below 2^-40, previous allowance 2^-30")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    selection()
