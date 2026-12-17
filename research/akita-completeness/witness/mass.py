"""Bound point probabilities after admission by certifying cyclotomic source rank."""
from fractions import Fraction as F
from math import comb
import json
from history import D, W, HERE, ALPHA, Q, levels, require, sample_source
from prefix import pattern, z_source, reverse_step

MOD, ROOT = 257, 3


def residue_rank(level, vectors):
    require(all(MOD % t for t in range(2,17)) and pow(ROOT,D,MOD) == MOD-1, "specialization")
    require(all(comb(D,i)%2==0 for i in range(1,D)), "Eisenstein")
    require(len(vectors)==level.live and all(len(v)==D for v in vectors), "shape")
    require(all(type(x) is int and 2*abs(x)*W*level.blocks<Q for v in vectors for x in v),"lift")
    powers = [pow(ROOT,i,MOD) for i in range(D)]
    columns = [sum(x*y for x,y in zip(powers,v))%MOD for v in vectors]
    columns += [0]*(level.positions*level.blocks-level.live)
    return matrix_rank(level, columns, MOD)


def matrix_rank(level, columns, prime):
    rows = [columns[j::level.positions] for j in range(level.positions)]
    r = 0
    for j in range(level.blocks):
        idx = next((i for i in range(r,len(rows)) if rows[i][j]!=0),None)
        if idx is None:
            continue
        rows[r],rows[idx] = rows[idx],rows[r]
        inv = pow(rows[r][j],-1,prime)
        rows[r] = [(x*inv)%prime for x in rows[r]]
        for i in range(r+1,len(rows)):
            y = rows[i][j]
            rows[i] = [(a-y*b)%prime for a,b in zip(rows[i],rows[r])]
        r += 1
    return r


def bits_bound(r,p):
    require(0<p<=1,"admission")
    u = 1/((ALPHA*comb(D,W)*2**W)**r * p)
    k = max(0,u.denominator.bit_length()-u.numerator.bit_length())
    k = max(0,k-int(u*2**k>1))
    require(k==0 or u*2**k<=1, "rounding")
    return k


def point_bound(level,vectors,p):
    r = residue_rank(level,vectors)
    parities = [sum(poly)%2 for poly in vectors]
    parities += [0]*(level.positions*level.blocks-level.live)
    r2 = matrix_rank(level,parities,2)
    odd_rows = sum(sum(parities[j::level.positions])%2 for j in range(level.positions))
    return dict(rank_lower=r,selected_single_response_bits=bits_bound(r,p),mod_two_rank=r2,
                selected_single_low_plane_bits=bits_bound(r2,p),
                forced_odd_ring_sums=odd_rows,constant_low_plane_excluded=odd_rows>0)


def report():
    l4,l5,_=levels()
    info=json.loads((HERE/'history.json').read_text())
    bad=json.loads((HERE/'prefix.json').read_text())
    ans={}
    for level,amp in [(l4,16),(l5,33)]:
        p = F(info[level.name]['fixture']['probability_lower'])
        ans[level.name]=point_bound(level,sample_source(level,amp),p)
    _,s4=reverse_step(pattern(),l4)
    ans['constructed_L4']=point_bound(l4,s4,F(bad['l4_pass_lower']))
    ans['constructed_L5_rank_only']=residue_rank(l5,z_source(pattern(),64,l5.live))
    return ans


if __name__ == '__main__':
    print(json.dumps(report(),indent=2))
