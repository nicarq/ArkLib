"""A two-transition test of the source relaxation in Akita, not a protocol transcript."""
from fractions import Fraction as F
from math import comb
from hashlib import shake_256, sha256
import json
from history import (D, W, Q, ALPHA, GAIN, HERE, checks, digits, dot, gram, levels, negashift, require)
from residue import TABLE, EPS, SCALE, direct_check

ZERO = (0,)*D


def walsh(a,b):
    return 1-2*((a & b).bit_count()%2)


def golay():
    a,b = (1,),(1,)
    for _ in range(4):
        a,b = a+b,a+tuple(-x for x in b)
    return a,b


def pack(logical):
    require(len(logical)==128,"native block")
    a,b = logical[:64],logical[64:]
    v = [0]*D
    for t in range(16):
        v[t],v[t+64] = a[4*t],b[4*t]
        for j in (1,2,3):
            x,y = a[4*t+j],b[4*t+4-j]
            v[t+j*16],v[t+(8-j)*16] = x+y,y-x
    return tuple(v)


def unpack(v):
    a,b = [0]*64,[0]*64
    for t in range(16):
        a[4*t],b[4*t] = v[t],v[t+64]
        for j in (1,2,3):
            x,y = v[t+j*16],v[t+(8-j)*16]
            require((x+y)%2==0, "nonintegral unpacking")
            a[4*t+j],b[4*t+4-j] = (x-y)//2,(x+y)//2
    return tuple(a+b)


def pattern():
    seq = golay()
    return [tuple(30*walsh(i,h)*walsh(j,p)*seq[q][t] for bank in range(2)
                  for t in range(16) for j in range(4*bank,4*bank+4))
            for i in range(4) for h in range(4) for p in range(8) for q in range(2)]


def z_source(response,b,live):
    polys = []
    for z in response:
        low,high = zip(*(digits(x,2,b) for x in z),strict=True)
        polys.extend([pack(low),pack(high)])
    require(len(polys)<=live, "Z exceeds source")
    return polys + [ZERO]*(live-len(polys))


def filter_test(c):
    require(len(c)==D and all(abs(x)<=1 for x in c) and dot(c,c)==W,"wrong shell")
    require(EPS<=4,"trig")
    r = W*4
    support = [(j,x) for j,x in enumerate(c) if x]
    return max(sum((abs(sum(x*axis[(k*j)%(2*D)] for j,x in support))+r)**2
                  for axis in TABLE) for k in range(1,D,2))


def pair():
    for ctr in range(1000):
        s = shake_256(('pair '+str(ctr)).encode()).digest(3*D)
        support = sorted(range(1,D),key=lambda j:s[2*j:2*j+2])[:W-1]
        tail = tuple(walsh(s[2*D+j],1) if j in support else 0 for j in range(1,D))
        x,y = (1,)+tail,(-1,)+tail
        if max(filter_test(x),filter_test(y)) <= (13*SCALE)**2:
            return x,y
    raise ValueError("no pair")


def mul(v,c):
    out = [0]*D
    for t,x in enumerate(c):
        if x:
            for j,a in enumerate(negashift(v,t)):
                out[j]+=a*x
    return tuple(out)


def reverse_step(z4,level):
    positive = [tuple(x//2 for x in z) for z in z4]
    physical = positive+[tuple(-x for x in v) for v in positive]
    logical = [unpack(v) for v in physical]
    require(all(-16<=x<=15 for v in logical for x in v), "base 32 digit")
    z3 = [tuple(x+32*y for x,y in zip(lo,hi,strict=True))
          for lo,hi in zip(logical[::2],logical[1::2],strict=True)]
    z3 += [ZERO]*(512-len(z3))
    source = z_source(z3,32,level.live)
    require(source == physical+[ZERO]*(level.live-len(physical)), "unpacking")
    return z3,source


def digest(vs):
    return sha256(b''.join(x.to_bytes(2,"little",signed=True) for v in vs for x in v)).hexdigest()


def run():
    require(__debug__, 'no optimization')
    direct_check(D,TABLE,EPS)
    a,b,_ = levels()
    schedule, = [r['schedule'] for r in json.loads((HERE/'input/fp32_dense.aks').read_text())['rows']
                 if r['schedule']['root']['input_witness_len']==2**30]
    step = schedule["recursive_folds"][2]["params"]
    e, = step["groups"]["entries"]
    require(step['witness_chunk']['num_chunks']==1 and e['profile']['blocks']['positions_per_block']==512
            and e['opening']['num_digits_fold']==2 and e['opening']['log_basis_open']==5 and
            e['profile']['inner']['digits']['num_digits']==1 and
            e['profile']['inner']['matrix']['security_route']['Linf']['ring_dimension']==128,"L3")
    require((a.positions,a.blocks,b.positions,b.blocks)==(256,8,128,7),"geometry")
    z4 = pattern()
    z3,s4 = reverse_step(z4,a)
    x,y = pair()
    require(x[0]-y[0]==2 and x[1:]==y[1:], "constant difference")
    z4_check = [tuple(c+d for c,d in zip(mul(s4[j],x),mul(s4[256+j],y),strict=True)) for j in range(256)]
    require(z4_check==z4,"response image")
    e4 = sum(dot(v,v) for v in z4)
    require(e4<=a.cap and max(abs(x) for v in z4 for x in v)<=31,"L4 admission")
    s5 = z_source(z4,64,b.live)
    blocks = [s5[i*128:(i+1)*128] for i in range(7)]
    require(max(abs(x) for v in s5 for x in v)*W*4 <= Q//2, "center")
    require(all(v==ZERO for v in s5[512:]), "additional segments")
    off,cross = gram(blocks,D)
    require(off==cross==0, "Gram obstruction")
    diag = [sum(dot(v,v) for v in block) for block in blocks]
    require(diag == [12902400]*4+[0]*3, "Gram diagonal")
    require(W*sum(diag)>b.cap, "energy")
    _,result = checks(a,s4,F(27,26))
    shell = comb(D,W)*2**W
    chance = GAIN/(2*D*ALPHA*shell*F(result['probability_lower']))
    require(chance < F(1,2**131), "conditional probability")
    require(max(filter_test(x),filter_test(y)) < (13*SCALE-351)**2, "strict inner shell")
    return dict(change_at_constant_upper=str(chance),specific_pair_lower=str(F(1,shell**2)),z3_min=min(map(min,z3)),z3_max=max(map(max,z3)),z3_sha256=digest(z3),
                l4_physical_source_energy=sum(dot(v,v) for v in s4),
                l4_pass_lower=result['probability_lower'],
                pair_positive=[(j,v) for j,v in enumerate(x) if v],
                pair_upper=[filter_test(x),filter_test(y)],filter_limit=(13*SCALE)**2,
                z4_sha256=digest(z4),z4_energy=e4,l4_cap=a.cap,
                l5_source_sha256=digest(s5),l5_gram_diagonal=diag,
                l5_internal_offdiag_sq=off,l5_cross_sq=cross,
                z5_energy=W*sum(diag),l5_cap=b.cap,l5_pass_probability=0)


if __name__ == "__main__":
    print(json.dumps(run(),indent=2))
