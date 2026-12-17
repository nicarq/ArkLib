from fractions import Fraction as F
from math import comb


def report():
    q=2**32-99
    grid=1/(1-(272*2048)*F(2**32-q,2**32))
    checked=0
    for n in range(27,35):
        ways=comb(34,n)
        checked+=ways
        choices=[range(94,94+n),range(128-n,128)]
        for positions in choices:
            rows={128*b+s for s in positions for b in range(8)}
            pieces={88*s+11*c+d for s in positions for c in range(8) for d in range(10)}
            assert len(rows)==8*n and len(pieces)==80*n
            assert min(pieces)//8>=1034 and max(pieces)//8<=1407
        caps=[]
        for e in [4,256]:
            t=(80*n-2047-49-e)//8
            if t<0:
                caps.append("none")
                continue
            gap=80*n-2047-8*t-e
            assert 49<=gap<57
            assert grid*F(2048,8**gap)<F(1,2**135)
            caps.append(str(t))
        print(n,"positions",8*n,"independent rows","scalar and polynomial caps",*caps)
    assert checked==sum(comb(34,d) for d in range(8))
    print("24 positions per band cannot supply 2048 columns from ten planes")
    assert 24*80<2048
    assert all(1034<=88*s//8<1408 for s in range(94,128))
    kept=set(range(94,128))-set(range(95,128,5))
    assert len(kept)==27 and 80*len(kept)-2047-4==109
    assert len({128*b+s for b in range(8) for s in kept})==216
    print("seven missing positions per band leave 216 rows and last codimension 109 when t=0")
    for r in range(1,9):
        need=[(256*r+48+e+79)//80 for e in [4,256]]
        for k,e in zip(need,[4,256],strict=True):
            gap=80*k-(256*r-1)-e
            assert 49<=gap<129
            assert grid*F(256*r,8**gap)<F(1,2**135)
        print(r,"distinct nonzero bands, minimum retained positions at t=0",*need)
    assert 129%q and all(i//128>=5 for i in range(709,1024))
    u=bytes([1])*2560
    base=[u[:s]+bytes([2])+u[s+1:] for s in range(128)]
    zero=bytes(2560)
    root=base*5+[zero]*(3*128)
    bands=[tuple(root[128*i:128*i+128]) for i in range(8)]
    assert len(set(bands)-{(zero,)*128})==1
    assert all(row==zero for row in root[709:])
    assert all(len(set(row[640:]))==1 for row in root)
    assert all(row[50] for row in base)
    assert all(row[94:98]==bytes(1+(s==i) for s in range(94,98)) for i,row in enumerate(base))
    assert 5%q and 80*4-255-4==61
    print("five equal nonzero bands and three zero bands, four independent rows, codimension 61")


if __name__=="__main__":
    report()
