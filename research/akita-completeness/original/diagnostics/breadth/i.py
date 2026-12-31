from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd, isqrt

import numpy as np

from law import _hi, _lo, _record, _signs, _worlds

_n = 256
_d = _n**4096
_k = _d * 40 // _n
_scale = 8 * 16 * _d**2
_s = _signs()
_r = np.arange(17)
_cost = (_r[:, None] + _r) % 17


@cache
def _weight(m):
    if not m:
        return 0
    w, rem = divmod(_d - (_n - m)**4096, m)
    assert not rem
    return w


@cache
def _quadratics(offset):
    z = np.arange(2*_lo, 2*_hi+1)
    a, b = np.mgrid[-1:2, -32:33]
    c = (16*((z+offset)%17) - a[..., None]*z*z - b[..., None]*z).max(axis=2)
    return a, b, c


def _spectrum(weights, offset):
    counts = np.zeros(17, dtype=np.int64)
    counts[offset%17] = 1
    for w in weights:
        counts = np.roll(counts, w) + np.roll(counts, -w)
    return counts


def _mobius(c, p):
    coeff = c.copy()
    moments = p.astype(np.int64)
    for i in range(8):
        a = coeff.reshape(-1, 2, 2**i)
        b = moments.reshape(-1, 2, 2**i)
        a[:, 1] -= a[:, 0]
        b[:, 0] += b[:, 1]
    return coeff @ moments


def _blocks(v, p, offset):
    rows, classes, counts = np.unique(p.reshape(16, 16), axis=0, return_inverse=True, return_counts=True)
    left = (_s[::16, :4] @ v[:4] + offset) % 17
    right = (_s[:16, 4:] @ v[4:]) % 17
    total = 0
    for j, row in enumerate(rows):
        x = np.bincount(left[classes == j], minlength=17)
        y = np.bincount(right[row], minlength=17)
        assert x.sum() == counts[j]
        total += x @ _cost @ y
    return total


def _limits(a, u, p):
    offset = 3*u
    v = a[u] + a[15-u]
    z = _s @ v
    c = (z+offset) % 17
    m = int(p.sum())
    maximum = 16*m
    total = int(c.sum())
    yield m*total//_n
    divisor = 2*gcd(*v.tolist())
    base = int(v.sum())
    support = [0] if not divisor else range(2*_lo + (base-2*_lo)%divisor, 2*_hi+1, divisor)
    yield m*max(((i+offset)%17 for i in support), default=0)
    hist = _spectrum(v, offset)
    assert np.array_equal(hist, np.bincount(c, minlength=17))
    yield np.minimum(m, hist[::-1].cumsum()[:-1]).sum()
    variance = int(_n*(c@c) - total**2)
    yield min(maximum, (m*total + isqrt(m*(_n-m)*variance))//_n)
    power = int(hist @ (1 << _r))**m // m**m
    yield min(maximum, power.bit_length()-1)
    primitive = np.cumsum(_n*c-total)
    edges = p.astype(np.int64) - np.roll(p, -1)
    span = int(primitive.max()-primitive.min())
    yield min(maximum, (m*total + span*int((edges>0).sum()))//_n)
    linear = c @ _s
    error = _n*c - total - _s @ linear
    yield min(maximum, (m*(total+error.max()) + (p@_s)@linear)//_n)
    pairs = int((p[:128] & p[::-1][:128]).sum())
    yield maximum - pairs*((32-2*offset)%17)
    collisions = np.bincount(c[p], minlength=17)
    yield min(maximum, 8*m + isqrt(24*(17*int(collisions@collisions)-m*m)))
    x = ((_s[p] @ a[u])+offset)%17
    y = (_s[p] @ a[15-u])%17
    hx, hy = (np.bincount(t, minlength=17) for t in (x,y))
    joined = int(x.sum()+y.sum())
    wraps = (hx[::-1].cumsum()[:-1] - hy.cumsum()[:-1]).max()
    yield joined - 17*max(0, wraps)
    yield min(maximum, joined - 17*max(0, (x@y-64*m+191)//192))
    signed = int(z[p].sum())
    yield maximum - (maximum - signed - m*offset)%17
    q, slope, constant = _quadratics(offset)
    yield ((q*(z[p]@z[p]) + slope*signed + m*constant).min()//16)
    crossings = sum(int((z[p]+offset >= 17*j).sum()) for j in range(-1, 3))
    yield signed + m*offset - 17*(crossings-2*m)
    yield _mobius(c, p)
    yield _blocks(v, p, offset)
    yield (hx @ _cost @ hy)//max(1,m)


def _world(w):
    truth = retained = rebate = unknown = union = 0
    totals = [0]*17
    wrong = np.zeros(17, dtype=np.int64)
    short = []
    for a, p, y in zip(w.cube[w.ok], w.pass3[w.ok], w.later[w.ok], strict=True):
        m = int(p.sum())
        c = int(y[p].sum())
        s = 16*m-c
        weight = _weight(m)
        stop = 16*(_d-weight*m)
        truth += stop + weight*c
        retained += 16*_d - min(_k, weight)*s
        if weight > _k:
            short.append((m, s))
            rebate += (weight-_k)*16*int((y[p]==0).sum())
        estimates = list(map(int, _limits(a, w.u, p)))
        for j,b in enumerate(estimates):
            assert 0 <= b <= 16*m
            if j in (13,14,15):
                assert b == c
            if j not in (0,16):
                assert b >= c, (j,w.u,b,c)
            wrong[j] += b < c
            totals[j] += stop + weight*b
        z = _s @ a.T
        bad = (z<_lo) | (z>_hi)
        assert np.array_equal(~bad.any(axis=1), p)
        upper = int((~bad[:, [w.u,15-w.u]].any(axis=1)).sum())
        credit = 16-(z[:,w.u]+z[:,15-w.u]+3*w.u)%17
        lower = max(0, int(credit @ (1-bad.sum(axis=1))))
        assert m <= upper and 0 <= lower <= s
        unknown += 16*_d - _weight(upper)*s
        union += 16*_d - _weight(upper)*lower
    pool = sum(s for _,s in short)
    moment = sum(m*s for m,s in short)
    jensen = 0
    dual = 0
    if pool:
        q,r = divmod(moment, pool)
        jensen = (pool-r)*(_weight(q)-_k) + r*(_weight(q+1)-_k)
        sizes = Counter(m for m,_ in short)
        dual = jensen
        for a,b in combinations(sorted(sizes),2):
            slope = _weight(b)-_weight(a)
            intercept = (b-a)*(_weight(a)-_k) - a*slope
            correction = sum(16*m*n*min(0, (b-a)*(_weight(m)-_k)-intercept-slope*m)
                             for m,n in sizes.items())
            dual = max(dual, (intercept*pool+slope*moment+correction)//(b-a))
    extra = [retained-rebate, retained-jensen, unknown, union, retained-dual]
    assert all(truth <= x <= retained for x in (extra[0], extra[1], extra[-1]))
    assert truth <= unknown <= union <= 16*_d*int(w.ok.sum())
    return [truth,retained,*totals,*extra], wrong


_methods = [
    ("Fresh cost independence","m and fresh cost mean","passing masks select specific residues"),
    ("Residue progression","m and gcd of signed coefficients","wide slabs cover all residues"),
    ("Unconditional residue capacities","m and cyclic residue convolution","small pass sets may take all expensive atoms"),
    ("Admission covariance","m and fresh cost variance","uncontrolled correlation when p is small"),
    ("Geometric mean of powers","m and fresh exponential cost sum","high residues dominate before filtering"),
    ("Cyclic prefix discrepancy","m and pass boundary in sign order","many disjoint runs and long prefix table"),
    ("Affine sign majorant","accepted sign means and uniform residual cap","sawtooth jumps give large residuals"),
    ("Opposite continuation pairs","double admissions under negation","asymmetric slabs leave singles"),
    ("Conditional residue collisions","m and equal-cost pair count","pair law of accepted masks required"),
    ("Marginal overflow cuts","two accepted site histograms","needs joint information with every gate"),
    ("Product witness for overflow","accepted site means and product","values near the cut expose little overflow"),
    ("Residue sum congruence","accepted sign sums","discount at most 16 per history"),
    ("Quadratic residue majorant","accepted first two raw sum moments","low degree misses wrap discontinuities"),
    ("Signed threshold integration","accepted raw sum and crossing counts","several extra cuts per gate system"),
    ("Boolean moment inversion","accepted subset moments and cost coefficients","exponential subset table"),
    ("Split sign continuation rectangles","suffix acceptance classes and half sums","exponentially many possible classes"),
    ("Independent accepted sites","accepted site marginal product","shared signs persist after filtering"),
    ("Zero-cost leak refund","retained total and leaking zero-cost counts","requires a certified cheap event on leaked mass"),
    ("Credit-weighted convexity","retained total and two leak credit sums per setup","mixed admission and credit still required"),
    ("Two-gate denominator","accepted credit and two-site pass count","two gates overstate full acceptance"),
    ("Credit-weighted union","fresh credit against each gate failure","overlap erases guaranteed credit"),
    ("Capacity-corrected secants","retained total, two credit sums and leak sizes","needs leakage size distribution"),
]


def _main():
    totals = [0]*24
    wrong = np.zeros(17, dtype=np.int64)
    for w in _worlds().values():
        values, mistakes = _world(w)
        weight2 = _weight(int(w.ok.sum()))
        totals = [t+weight2*x for t,x in zip(totals,values,strict=True)]
        wrong += mistakes
    truth, retained, *results = totals
    assert truth*10**12//_scale == 474522974356
    assert retained*10**12//_scale == 535231119727
    assert set(np.flatnonzero(wrong)) == {0,16}
    for j,((name,inputs,limit),value) in enumerate(zip(_methods,results,strict=True),1):
        kind = "exact" if 14 <= j <= 16 else "bound"
        note = ""
        if j in (1,17):
            kind = "refuted"
            note = f", {wrong[j-1]} histories under"
        else:
            assert truth <= value <= _scale
        _record(f"i{j:02d}", name, inputs, kind,
                f"joint {value/_scale:.9f} vs {truth/_scale:.9f}{note}", limit)


if __name__ == "__main__":
    _main()
