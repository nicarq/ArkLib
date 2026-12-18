from fractions import Fraction as F
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
Q = 2**32-99
N = 2048
R = 61


def raw_rank():
    used = set()
    costs = []
    for r in range(65,109):
        indices = {}
        for j in range(16,256):
            p = r*256+j-16768
            if p<0:
                assert r==65 and j<128
                continue
            i,u = divmod(p,11)
            assert i not in used
            for k in range(8):
                g,d = divmod(8*u+k,11)
                assert 0<=g<8 and 0<=i<1024
                assert (i,g,d) not in indices
                indices[i,g,d] = 2 if d==10 else 3
        used.update(i for i,_,_ in indices)
        if r>65:
            costs.append(sum(indices.values()))
    assert min(costs)==5585
    earlier,selected = 82,27
    dimension = earlier+selected-2
    loss = 2*256*(min(costs)-24*dimension)-32*1024*42
    trials = 2*(2*comb(selected,2)+selected*(selected-1))
    margin = loss-trials.bit_length()
    assert margin>160000
    assert (2**32-Q)*1024*2048*2 < 2**32
    assert Q-2*32**2>0 and Q>2*R
    print("Common omission. Minimum bits per 256, span, cases with density factor, margin",
          min(costs),dimension,trials,margin)
    return F(1,2**margin)


def excluded():
    out = []
    def emit(n,known=False):
        out.extend([known]*n)
    emit(256*11,True)
    emit(2048*11)
    emit(8*256*11,True)
    emit(256*11)
    assert len(out)==50688
    for w in [128,64]:
        emit(32*(8*256 if w==128 else 128),w==128)
        emit(32*(256 if w==128 else 128))
        emit(2*w*11)
    assert 28032*N+len(out)==57546368
    cut = {128+j//N for j,known in enumerate(out) if not known}
    assert cut == set(range(129,141))|{151,152}|set(range(184,195))
    assert 2*109==218 and 110*512*8==220*N
    offset = 15808*128 + 110*8*N - 29*1024*128
    assert offset==12*N
    offset += (512+2048)*8
    assert offset==22*N and offset+3*256*8==25*N
    offset += 5*256*8
    assert offset==27*N
    for w in [128,64]:
        offset += 32*(5*256 if w==128 else 2*128)+2*w*8
    assert 52*N<offset<=53*N and 29*1024*128+offset==3908608
    print("Unrevealed columns",sorted(cut))
    return cut


def rank_cost():
    cut = excluded()
    p = (N-1)+511+255+(N-1)+511+3*511
    assert p==6904
    mass = F(0)
    for a in range(4):
        fixed = set(range(64*a,64*a+53))
        invisible = set(range(224,256)) if a!=3 else set()
        assert not invisible & (cut|fixed)
        available = set(range(16,216))-fixed-cut
        w = 110-(12 if invisible else 0)
        counts = []
        for omit in range(82,109):
            live = {j for j in available if 82+j//8!=omit}
            digits = set()
            for j in live:
                for d in range(8):
                    row,t = divmod(82*64+j*8+d,64)
                    g,b = divmod(t,8)
                    assert (row,g,b) == (82+j//8,j%8,d)
                    assert row!=omit and (row,g,b) not in digits
                    digits.add((row,g,b))
            assert not (live|invisible)&{218,219}
            assert 64*a+25 in fixed
            counts.append(len(digits)//8)
        gap = min(counts)-w
        assert gap>=16
        margin = min(4*(8*gap*r-p)-64*r for r in range(R+1,257))
        assert margin>=160
        rate = F(1,2**(32*gap-64))
        mass += F(2,2**margin)/(1-rate)
        threshold = (4*p)//(32*gap-64)
        print("Output, available, retained, W, gap, largest rank without positive margin, bits",
              a,len(available),min(counts),w,gap,threshold,margin)
    assert mass<F(1,2**157)
    assert 4*(8*16*R-p)<64*R and 4*(8*16*(R+1)-p)-64*(R+1)==160
    assert 4*(8*15*(R+1)-p)<64*(R+1)
    return mass


def thinning():
    assert 64+3*R-255 == -8 and 128+3*R>255
    assert 64+4*R>255
    tv = F(1,2*Q**4)
    assert tv < F(1,2**128)
    print("One half below 2^-128. Eight below 2^-125. Full projection and naive mode count fail.")
    return 8*tv


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    extra = raw_rank()+rank_cost()+thinning()
    carried = F(5,2**382)+F(1,2**123)+F(1,2**9999)+F(12,2**7000)+F(57,2**128)+F(1,2**121)
    assert F(1009,1000)*(extra+carried)<F(1,2**119)<F(1,2**30)
    assert (ROOT/"refs/schedule-catalog.tsv").read_text().splitlines()[93].split("\t")[5]=="73231"
    print("Selected rank, thinning, comparison and marked-row costs below 2^-119. Proof 73231 bytes.")
