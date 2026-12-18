from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"pairenergy"))
from cell_moments import Q, CELL, K, D, TRANSFER, SPECTRAL, EXCESS, schedule, tail
from periodic import BALL
from mode_bounds import GRID, cos_bound, transform, digits

TAPE = F(2**32,Q)**256
ANCHORS = (862,864,959,961)
LOW, OPEN, HIGH = 26,47,9
MIDDLE = {3:52,11:48}
SPLIT = 15
H0 = 1070


def usable(slot,period):
    if not 0<=slot<11264:
        return False
    row,offset = divmod(slot,11)
    return row%period in {i%period for i in ANCHORS} and 8*offset%11<=2


def placements():
    assert BALL==5864384
    assert schedule()==[(8,6),(16,3),(16,3),(32,2)]
    proof=(ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")
    assert proof[0]=="fp32_dense" and proof[5]=="73231"
    for s in range(11):
        layers=[divmod(8*s+i,11) for i in range(8)]
        assert (8*s%11<=2)==all(d<10 for _,d in layers)
        assert len(set(layers))==8
        if 8*s%11>2:
            continue
        for start in range(0,2048,16):
            labels=set()
            for i in range(16):
                for j in range(128):
                    block,k=divmod((start+i-16*j)%2048,256)
                    b,d=layers[block]
                    labels.add((256*b+k,d))
            assert len(labels)==2048
    for p in (1,2,4,8):
        counts=[sum(usable(256*r+j-16768,p) for r in range(66,109)) for j in range(256)]
        assert min(counts)==(3 if p==8 else 11)
        print("period, columns, min and max usable rows",p,len(counts),min(counts),max(counts))
    assert not usable(10,1)
    print("direct proof bytes",proof[5])


def low_group():
    masses=[]
    for k in range(8):
        upper=max(transform([(z,2*digits(z)[0]**2) for z in range(p,256,2)],16*k)[0]
                  for p in (0,1))
        masses.append(upper)
    assert sum(masses)<=F(64001,1000)
    for k in range(1,8):
        for x in range(8):
            assert sum(cos_bound(64*(k*i+x))[1] for i in range(8))<=GRID//10**30
    assert F(1,46340)**2>=F(5000000001,10**10)**31
    moments=[1]+[0]*8
    scalar=[F(max(sum(x**(2*d) for x in range(-8+p,8,2)) for p in (0,1)),8)
            for d in range(9)]
    for i in range(16):
        w=1+int(i%4!=0)
        moments=[sum(comb(n,d)*moments[n-d]*scalar[d]*w**d for d in range(n+1))
                 for n in range(9)]
    e=TRANSFER*(F(moments[8],28**8)+TAPE*F(64001,1000)**8/46340)
    assert (LOW-1)**8<e<=LOW**8
    print("low mass and eighth norm in thousandths",ceil(1000*sum(masses)),LOW*1000)


def middle_scalar(h):
    values=[[(z,2*digits(z)[1]**16) for z in range(p,256,2)] for p in (0,1)]
    total=max(transform(v,0)[0] for v in values)
    kept=0
    for k in range(1,65):
        if k<=16 and all(transform(v,k)[1]<=0 for v in values):
            assert all(cos_bound(2*k*d)[0]>=0 for d in range(-4,5))
            continue
        coeff=max(transform(v,k)[0] for v in values)*(1 if k==64 else 2)
        norm=sum(F(ceil(F(max(map(abs,cos_bound(2*k*d)))*10**12,GRID)),10**12)**h
                 for d in range(-4,4))/8
        total+=coeff*TAPE*norm**31
        kept+=1
    assert (MIDDLE[h]-1)**8<TRANSFER*total<=MIDDLE[h]**8
    print("rows, charged modes, middle square norm",h,kept,MIDDLE[h])


def opening():
    assert all(max(abs(digits(x)[0]),abs(digits(x)[1]))<=4 for x in range(-4,5))
    e=F(sum(i**16 for i in range(-8,8)),16)*F(2**32,Q)+F(11*8**16,Q**4)
    assert (OPEN-1)**8<TRANSFER*max(4**16,e)<=OPEN**8
    assert TRANSFER*2027025*(3*110*31*16)**8 < (HIGH*126976-83776)**8
    print("opening and high square norms",OPEN,HIGH)


def raw_inputs(h,wide,extra_opening,suffix):
    front=224*(8*(LOW+MIDDLE[h]+HIGH)+6*OPEN)
    images=7*SPECTRAL[2]+SPECTRAL[10]+4*SPECTRAL[1] if wide else (
        max(2*SPECTRAL[12],4*SPECTRAL[5]+SPECTRAL[4],2*SPECTRAL[10]+SPECTRAL[4])+4*SPECTRAL[1])
    a=8*K*(front+suffix+(extra_opening==1)*224*OPEN)
    b=K*(images+8*224*OPEN*(extra_opening==2))
    d=D*(8*224*HIGH+28*EXCESS)
    return tuple(F(ceil(v*100),100) for v in (a,b,d))


def blocks():
    assert 186*(25*CELL+28*6000)+37531648<=126976*H0
    assert K*K>=F(9*52,126976**2) and D>=F(186,126976)
    for r in range(512):
        first=[1024*b+r+i for b in range(SPLIT) for i in (0,512)]
        assert [sum(x<12288 and x//16%3==j for x in first) for j in range(3)]==[8]*3
        assert sum(12288<=x<15808 for x in first)==6
        rest=[1024*b+r+i for b in range(SPLIT,29) for i in (0,512)]
        assert sum(x<15808 for x in rest)==int(r<448)
        assert tail(r)+tail(r+512)<=2*CELL
    for h,wide in ((3,False),(11,False),(11,True)):
        for extra in (0,1,2):
            print("rows, wide, opening, A, B, shift",h,wide,extra,*raw_inputs(h,wide,extra,2*CELL))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    placements()
    low_group()
    for count in MIDDLE:
        middle_scalar(count)
    opening()
    blocks()
