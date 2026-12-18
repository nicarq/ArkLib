from functools import cache
from math import gcd
from pathlib import Path

Q = 2**32-99
PERIODS = (1,2,4,8,16)
ROOT = Path(__file__).resolve().parents[1]


def counts(r, wait_for_word=False):
    slots = range(256*r, 256*(r+1))
    allowed = [c for c in range(2560) if 6*c in slots and 6*c+5 in slots]
    by_words = [h*5+b for h in range(512) for b in range(5)
                if 256*r <= h*30+6*b and h*30+6*(b+1) <= 256*(r+1)]
    assert by_words == allowed and len(allowed) == 42
    assert len({c//5 for c in allowed}) <= 10
    preceding = [c for c in range(allowed[0]//5*5,allowed[0])]
    assert all(c%5 < 4 for c in preceding)
    assert all(j//6 < allowed[0] for j in range(max(0,slots.start-30),slots.start))
    if wait_for_word:
        allowed = [c for c in allowed if 30*(c//5) >= slots.start]
    return sum(4 if c%5 == 4 else 7 for c in allowed)


def opening_support(t):
    sources = {i//8 for i in range(11*t,11*(t+1))}
    holes = {(i-256*k)%22 for i in sources for k in range(5)}
    direct = {j%22 for j in range(256) for k in range(5) for i in range(8)
              if ((256*k+j)*8+i)//11%16 == t}
    assert holes == direct
    return len(holes)


def charge(p):
    if p <= 2:
        return 11*p, 0
    if p <= 8:
        return 11+11, 0
    return 11+5, (256+4*(5+9))*32


@cache
def margin(nuisance):
    return min(counts(r)-3*(r+nuisance) for r in range(60))


def mask_bits(p):
    return ((1+4*(1024//p))**(64*p)).bit_length()


def exponent(p, lanes, uniform, nuisance, opening):
    w = 64*lanes
    extra = mask_bits(p) if uniform else 0
    threshold = 0 if uniform and p <= 2 else 46
    fail = w*margin(nuisance)-opening-extra-8-threshold
    if fail <= 1:
        return "-"
    assert Q**230 > 128**15*2**7000 and Q**25 > 2**790
    assert fail+2 < 790*w
    return fail-1


def exception(p, lanes, uniform):
    return exponent(p,lanes,uniform,*charge(p))


def added_templates(p, lanes, per_tail_word):
    w = 64*lanes
    bits = exception(p,lanes,False)
    assert bits+8 < 7000*per_tail_word and bits+8 < 790*w
    assert 2*(p-1) <= 30 and 4*2**82 < 5*(2**82-1)
    print("No exterior tests",p,lanes,per_tail_word,512*w+230*(p-1)*per_tail_word,bits)


def replay():
    assert 2*99*10*2048 < 2**32
    assert len([h for h in range(512) if 43<=5*h and 5*h+4<=169]) == 25
    assert 2*2048**2 < Q and 51*64*1024 < Q//2
    assert 2*60*2 < 256 and 5*282 == 1410 and 512-282 == 230
    assert Q**1000 > 2**31999
    assert 4*7+4 == 32
    print("Templated rows, opening period, pivot cost, opening bits, margin, mask bits")
    for p in PERIODS:
        assert 1024%p == 0
        period = 11*p//gcd(8,11*p)
        assert period == (22 if p==16 else 11)
        m = margin(charge(p)[0])
        assert m == (57 if p==1 else 42 if p==16 else 24)
        print(p,period,*charge(p),m,mask_bits(p))
    print("Bound on fraction of exceptional tables, in bits")
    print("Period, lanes, ordinary guarantee, simultaneous mask guarantee where listed")
    for p,n in [(1,1),(2,1),(4,1),(4,2),(8,1),(8,4),(16,4),(16,7),(16,32)]:
        print(p,n,exception(p,n,False),exception(p,n,True))
    assert min(exception(p,1,False) for p in PERIODS[:4]) >= 1481
    assert exception(16,4,False) == 713 and exception(16,3,False) == "-"
    assert exception(16,7,True) == 579
    assert exception(16,32,False) == 75977
    assert exception(16,32,True) == 67779
    old = min(counts(r,True)-3*(r+16) for r in range(60))
    assert old == 31 and old*320-9984-8-46 == -118
    assert (1+128+128**2+128**3+128**4)*2 < Q
    print("Whole-polynomial margin before refinement",old,"five-lane balance",-118)
    added_templates(16,4,1)
    added_templates(16,32,2048)
    print("Template, residues affected, margin, one lane fixed point, three lanes all points")
    for t in range(16):
        s = opening_support(t)
        assert s == (13 if t in (2,5,10,13) else 10)
        fixed = exponent(16,1,False,16+s,0)
        simultaneous = exponent(16,3,False,16+s,4*(5+9)*32)
        assert fixed == (137 if s == 13 else 713)
        assert simultaneous == ("-" if s == 13 else 457)
        print(t,s,margin(16+s),fixed,simultaneous)
    data = (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")
    assert data[0:2] == ["fp32_dense","final=30:1;precommitted="] and data[5] == "73231"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    replay()
