"""Exact one-step inequalities for frozen physical source blocks at two L2 folds."""
import csv
import hashlib
import json
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent

D, W, B = 128, 31, 64
ALPHA, DELTA = F(12, 25), F(91, 100000)
GAIN = W * (1 + DELTA)
P = F(W, D)
Q = 2**32 - 99
QUANT = 10**15


def require(ok, message):
    if not ok:
        raise ValueError(message)


def upper_sqrt(x):
    require(x >= 0, "negative square root")
    if x == 0:
        return F(0)
    return F(1 + isqrt((x.numerator * QUANT**2) // x.denominator), QUANT)


@dataclass(frozen=True)
class Level:
    name: str
    positions: int
    blocks: int
    live: int
    cap: int

    @property
    def n(self):
        return self.positions * D

    @property
    def model_energy(self):
        e = self.cap * 39 * 100 // (40 * 103 * W)
        require(ceil(F(e * 40 * 103 * W, 39 * 100)) == self.cap, "cap mismatch")
        return e

    @property
    def markov_source(self):
        return int(self.cap * F(39, 40) / GAIN)


def levels():
    with (HERE.parent / 'refs/schedule-catalog.tsv').open() as f:
        matches = [r for r in csv.DictReader(f, delimiter='\t') if
                   r['family'] == 'fp32_dense' and r['logical_key'] == 'final=30:1;precommitted=']
    row, = matches
    require((row['proof_bytes'], row['fold_levels']) == ("73231", "7"), "different catalog")
    source = json.loads((HERE/'input/fp32_dense.aks').read_text())
    s, = [r["schedule"] for r in source["rows"] if r["schedule"]["root"]["input_witness_len"] == 2**30]
    steps = [s['root'], *s['recursive_folds'], s['terminal']]
    require(len(steps) == 7, "schedule depth")
    out = []
    for idx, step in enumerate(steps):
        if idx < 6:
            require(step['output_witness_len'] == steps[idx + 1]['input_witness_len'], "disconnected")
            require(f"in={step['input_witness_len']},out={step['output_witness_len']}" in row['policy'], "catalog shape")
        if idx < 4:
            continue
        if idx != 6:
            params = step["params"]
            require(params['witness_chunk']['num_chunks'] == 1, "multiple chunks")
            require(params['source_encoding'] == {'TensorSubfieldProjection': {'extension_degree':4}}, "packing")
            e, = params['groups']['entries']
            p, o = e['profile'], e['opening']
            require(o["opening_method"] == "EvaluationTrace" and
                    (o["log_basis_open"], o["num_digits_fold"]) == (6, 2), "response shape")
        else:
            p = o = step
            require(p['fold'] == {'log_basis':6, 'num_digits':2}, 'terminal digits')
        require(o['fold_challenge_config'] == {'count_pm1':31,'count_pm2':0}, "challenge")
        require(p['inner']['digits']['num_digits'] == 1, "inner depth")
        shape = p['blocks']
        r = p['inner']['matrix']['security_route']['L2']
        level = Level(('L4','L5','T')[idx-4], shape['positions_per_block'], shape['live_blocks'],
                      shape['live_ring_elements_per_claim'], r['response_l2_sq_cap'])
        require((level.blocks-1)*level.positions < level.live <= level.blocks*level.positions and
                step['input_witness_len'] == level.live*D, "padding")
        proof, = r['norm_proof_shape'].values()
        require(proof['physical_response_len'] == level.n, "physical length")
        out.append(level)
    return out


def balanced(x, b=B):
    return (x + b//2) % b - b//2


def digits(x, depth=2, b=B):
    a = []
    for _ in range(depth):
        r = balanced(x,b)
        a.append(r)
        x = (x-r)//b
    require(x == 0, "digit overflow")
    return a


def offset_digits(x, depth, b):
    y = x + (b//2)*((b**depth-1)//(b-1))
    require(0 <= y < b**depth, 'digit overflow')
    return [y//b**i % b - b//2 for i in range(depth)]


def digit_certificate(level, nxt):
    n = level.n
    pts = {}
    for x in range(-2080, 2016):
        e = sum(r*r for r in digits(x))
        if x*x not in pts or e > pts[x*x][0]:
            pts[x*x] = e,x
    hull = []
    def slope(a,b):
        return F(b[1]-a[1],b[0]-a[0])
    for x2,(e,x) in sorted(pts.items()):
        v = (x2,e,x)
        if hull and e <= hull[-1][1]:
            continue
        while len(hull)>1 and slope(hull[-2], hull[-1]) <= slope(hull[-1],v):
            hull.pop()
        hull.append(v)
    u,v = next((a,b) for a,b in zip(hull,hull[1:]) if n*a[0] <= level.cap <= n*b[0])
    theta = slope(u,v)
    a = u[1] - theta*u[0]
    require(theta >= 0 and all(e <= a + theta*cost for cost,(e,_) in pts.items()), "majorant")
    upper = n*a + theta*level.cap
    count = (level.cap-n*u[0])//(v[0]-u[0])
    lower = (n-count)*u[1] + count*v[1]
    require((n-count)*u[0]+count*v[0] <= level.cap and lower <= upper, "witness")
    require(1024*n <= level.cap and digits(32)==[-32,1], "constant example")
    return dict(response_count=n,cap=level.cap,theta=str(theta),intercept=str(a),
                unpacked_upper_floor=int(upper),unpacked_lower=lower,
                mixture=[[n-count,u[2]],[count,v[2]]],
                packed_constant_32=7*n*1025//4,next_energy_only_markov_threshold=nxt.markov_source,
                packed_digit_upper=int(2*upper))


def sample_source(level, amplitude):
    """Deterministic stress fixture, with no claim of reachability or randomness."""
    raw = hashlib.shake_256(('frozen vectors 1 '+level.name).encode()).digest(2*level.live*D)
    return [tuple(int.from_bytes(raw[k:k+2],'little')%(2*amplitude+1)-amplitude
                  for k in range(j,j+2*D,2)) for j in range(0,len(raw),2*D)]


def negashift(v, t):
    d = len(v)
    return tuple(v[(j-t)%d]*(-1 if ((j-t)//d)%2 else 1) for j in range(d))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))


def correlations(xs,ys,d):
    """All sums of dot(x, X^t y) by exact Kronecker substitution."""
    require(len(xs)==len(ys), "column count")
    peak = max(abs(a) for r in (xs,ys) for v in r for a in v)
    shift = (4*len(xs)*d*peak**2+1).bit_length()
    base = 1<<shift
    def poly(v):
        require(len(v)==d, 'ring dimension')
        return sum(a<<(shift*i) for i,a in enumerate(v))
    z = sum(poly(x)*poly(y[::-1]) for x,y in zip(xs,ys))
    coeff = []
    for _ in range(2*d-1):
        a = (z+base//2)%base-base//2
        coeff.append(a)
        z = (z-a)//base
    require(z==0, "carry")
    return [coeff[d-1]] + [coeff[d-1+t]-coeff[t-1] for t in range(1,d)]


def gram(blocks, d):
    off, cross = 0,0
    for i,xi in enumerate(blocks):
        g = correlations(xi,xi,d)
        off += d*dot(g[1:],g[1:])
        for yj in blocks[:i]:
            g = correlations(xi,yj,d)
            cross += d*dot(g,g)
    return off,cross


def energy_failure(blocks, cap):
    total = sum(dot(x,x) for block in blocks for x in block)
    off,cross = gram(blocks,D)
    var = 2*F(W*(W-1),D*(D-1))*off/ALPHA + 4*(GAIN/D)**2*cross
    slack = cap-GAIN*total
    fail = var/(var+slack**2) if slack > 0 else F(1)
    return total,var,min(F(1),GAIN*total/cap,fail)


def range_failure(blocks, t):
    """Chernoff with a rational exponential base t > 1 and upward rounding."""
    require(t>1, "exponential base")
    @lru_cache(None)
    def coeff(a):
        return ceil(QUANT*(1+P*((t**a+t**(-a))/2-1)))
    pref = (t**(-2016)+t**(-2081))/ALPHA**len(blocks)
    cost = 0
    for ring in zip(*blocks,strict=True):
        y = QUANT
        for v in ring:
            for a in v:
                y = (y*coeff(abs(a))+QUANT-1)//QUANT
        cost += D*y
    return min(F(1),F(ceil(cost*pref),QUANT))


def checks(level,source,t):
    require(len(source) == level.live and all(len(v)==D for v in source),'source geometry')
    require(all(type(a) is int for v in source for a in v), "nonintegral")
    require(max(abs(a) for v in source for a in v)*W*level.blocks <= Q//2,'possible field wrap')
    padded = source+[(0,)*D]*(level.positions*level.blocks-level.live)
    blocks = [padded[j:j+level.positions] for j in range(0,len(padded),level.positions)]
    total,var,e = energy_failure(blocks,level.cap)
    r = range_failure(blocks,t)
    return blocks,dict(source_energy=total, planner_source=level.model_energy,
                       energy_variance_upper=str(var),energy_failure_upper=str(e),range_failure_upper=str(r),
                       probability_lower=str(max(0,1-e-r)),exponential_base=str(t))


def report():
    evidence = json.loads((HERE.parent/'results/bounds.json').read_text())['128']['rational']
    require(F(evidence["alpha"]) >= ALPHA and F(evidence["excess"]) <= DELTA, "covariance constants")
    ll = levels()
    res = {}
    for level,nxt,h,t in zip(ll[:2],ll[1:],[16,33],[F(27,26),F(46,45)],strict=True):
        blocks,result = checks(level,sample_source(level,h),t)
        res[level.name] = dict(digit_envelope=digit_certificate(level,nxt),fixture=result)
    return res


if __name__ == '__main__':
    print(json.dumps(report(),indent=2))
