from fractions import Fraction as _Q
from math import comb as _choose, isqrt as _isqrt

import numpy as np
from scipy.optimize import linprog as _lp

from law import _record, _worlds

_n = 256
_grid = range(_n + 1)
_tape = _n**4096
_h = tuple(_Q(max(_n - 40*k, 0), _n) for k in _grid)
_miss = tuple((_n-k)**4096 for k in _grid)
_bill = tuple(max(_miss[k], int(h*_tape)) for k,h in enumerate(_h))
_eps = _Q(1, 2**149)


def _chebyshev(x, degree):
    values = [1, x]
    for _ in range(2, degree+1):
        values.append(2*x*values[-1] - values[-2])
    return values


def _polynomial():
    basis = [_chebyshev(_Q(k, 128)-1, 18) for k in _grid]
    matrix = np.array(basis, dtype=float)
    fit = _lp(matrix.sum(axis=0), -matrix, -np.array(_h, dtype=float), bounds=(None, None))
    assert fit.success
    weights = [_Q(round(x*10**9), 10**9) for x in fit.x.tolist()]
    values = [sum(x*w for x,w in zip(row, weights, strict=True)) for row in basis]
    deficit = max(h-v for h,v in zip(_h, values, strict=True))
    return [v+deficit for v in values]


def _newton():
    coeff = [sum((-1)**(j-i)*_choose(j,i)*_h[i] for i in range(min(j+1,7))) for j in _grid]
    return [sum(_choose(k,j)*coeff[j] for j in range(k+1)) for k in _grid]


def _formulas(k):
    p = _Q(k,_n)
    q = 1-p
    x = 40*p
    z = 1-x
    yield q**40
    yield _Q(_choose(_n-k,40),_choose(_n,40))
    yield sum(_choose(128,j)*p**j*q**(128-j)*(1-_Q(40*j,128)) for j in range(4))
    yield q**40*(1-780*p*p*q**22)
    yield q**24*(1-8*p)**2
    yield (_chebyshev((17-32*p)/15,5)[5]/_chebyshev(_Q(17,15),5)[5])**2
    cosines = _chebyshev(1-2*p,10)
    yield (11+2*sum((11-j)*cosines[j] for j in range(1,11)))/121
    delta = _Q(1,8)
    yield (max(z+delta,0)**2-max(z-delta,0)**2)/(4*delta)
    yield 1/sum(x**i for i in range(13))
    yield (1+z)**16/(2*sum(_choose(16,i)*z**(i-1) for i in range(1,16,2)))
    yield _Q(sum(j > 16*x for j in range(1,17)),16)
    contact = _Q(96-40,40*95)
    yield (1-40*contact)*(q/(1-contact))**96
    square = (z*z + 1600*p*q/256)*_n**4
    assert square.denominator == 1
    yield (z+_Q(_isqrt(square.numerator-1)+1, _n**2))/2


def _probes(bits, work):
    pair_sum = bits[:128].astype(int) + bits[:127:-1]
    both, split = int((pair_sum==2).sum()), int((pair_sum==1).sum())
    yield sum(_choose(split,j)*_h[2*(both+j)] for j in range(min(split+1,4))) / _Q(2**split)
    prefix = np.concatenate(([0], np.cumsum(np.r_[bits,bits[:39]])))
    yield _Q(int((prefix[40:]==prefix[:-40]).sum()), _n)
    first = int(prefix[32])
    if first >= 7:
        yield _Q(0)
    else:
        pieces = 8 if first == 0 else 2
        yield sum(_h[first+pieces*int(part.sum())] for part in np.split(bits[32:],pieces))/pieces
    hits = 0
    for queries,bit in enumerate(bits,1):
        hits += int(bit)
        if hits == 7:
            break
    work.append(queries)
    yield _h[hits]
    yield _h[int(bits.reshape(16,16).any(axis=1).sum())]
    polynomial = 1
    for bit in bits:
        if bit:
            polynomial ^= (polynomial << 1) & 31
    residue = sum(i for i in (1,2,4) if polynomial & (1 << i))
    yield _h[residue]


_methods = [
    ("Independent block miss", "40 joint misses", "must integrate 40 fresh trials on one output"),
    ("Distinct coupon avoidance", "40 distinct attempts", "correction shrinks as the attempt set grows"),
    ("Bernstein stop loss", "0 through 3 hits among 128", "needs low counts across 128 probes sharing one output"),
    ("Isolated pair rebate", "40 misses and a specific pair with 62 misses", "needs a lower bound on a mixed event"),
    ("Squared affine filter", "miss moments 24 through 26", "signed cancellation between moments"),
    ("Chebyshev interval filter", "moments through 10", "oscillations persist at high admission"),
    ("Fejer kernel", "ten cosine moments", "side lobes leak at ordinary p"),
    ("Uniform jitter", "truncated second moments at two cutoffs", "needs local history mass near the kink"),
    ("Finite geometric reciprocal", "reciprocal of 13 powers", "requires a nonlinear expectation near zero"),
    ("Rational sign filter", "rational function of signed deficit", "leakage grows at large negative deficits"),
    ("Layer sum", "16 strict threshold masses", "coarse tests overcharge low admissions"),
    ("Tangent to a high moment", "96 joint misses", "pays more than one on zero admissions"),
    ("Variance relaxation", "conditional binomial variance", "square root retains a positive floor"),
    ("Grid majorant", "18 Chebyshev moments", "grid certificate requires new nodes or interval proof"),
    ("Newton inversion", "all factorial moments of the pass count", "degree grows with the attempt space"),
    ("Retry exhaustion alone", "4096 joint misses", "omits the cap loss on small positive admissions"),
    ("Antipodal stratification", "full and split sign pairs", "needs the joint pair-count distribution"),
    ("Cyclic probe avoidance", "length 40 empty runs", "clustering hurts the cyclic order"),
    ("Adaptive expansion", "32 exact signs then a scaled subsample", "needs a conditional unbiased second stage"),
    ("Seventh witness stopping", "ordered passes through the cutoff", "worst case inspects every attempt"),
    ("Occupied bins", "nonempty groups of 16", "needs enough distinct occupied bins"),
    ("Residue certificate", "parities of singles, pairs and quartets", "aliases large counts into the charged region"),
]


def _main():
    rows = [w.pass3[w.ok] for w in _worlds().values()]
    masks = np.vstack(rows)
    counts = masks.sum(axis=1).tolist()
    assert len(rows) == 8 and len(counts) == 1756
    assert counts.count(0) == 74 and sum(0<k<7 for k in counts) == 333
    weights = [_Q(_tape-(_n-len(row))**4096, len(row)*_tape) if len(row) else 0 for row in rows]
    cuts = np.cumsum([0]+list(map(len,rows)))
    truth = [_h[k] for k in counts]
    assert sum(truth) == _Q(60952,_n)
    assert all(b <= (h+_eps)*_tape for h,b in zip(_h,_bill,strict=True))

    def _totals(values, scale=1):
        sums = [_Q(sum(values[a:b]),scale) for a,b in zip(cuts[:-1],cuts[1:],strict=True)]
        selected = sum(w*v for w,v in zip(weights,sums,strict=True))/8
        return sum(sums)/(8*_n), selected

    fresh, _ = _totals(truth)
    _, selected = _totals([_bill[k] for k in counts], _tape)
    curves = list(zip(*map(_formulas,_grid),strict=True)) + [_polynomial(), _newton()]
    assert tuple(curves[-1]) == _h
    assert all(v >= h for curve in curves for v,h in zip(curve,_h,strict=True))
    guesses = [[curve[k] for k in counts] for curve in curves]
    guesses.append([_miss[k] for k in counts])
    work = []
    guesses.extend(zip(*(_probes(bits,work) for bits in masks),strict=True))
    assert len(guesses) == len(_methods) == 22
    assert list(guesses[14]) == list(guesses[19]) == truth
    assert len(set(tuple(v) for i,v in enumerate(guesses,1) if i!=16)) == 20
    for i, ((name, inputs, obstacle), values) in enumerate(zip(_methods,guesses,strict=True),1):
        scale = _tape if i==16 else 1
        low = sum(v<h*scale for v,h in zip(values,truth,strict=True))
        f,s = _totals(values,scale)
        assert (low == 333 and f < fresh and s+_eps < selected) if i==16 else (
            low == 0 and f >= fresh and s+_eps >= selected)
        status = "refuted" if low else "exact" if f==fresh else "bound"
        result = f"fresh {float(f):.8f}/{float(fresh):.8f} selected {float(s+_eps):.8f}/{float(selected):.8f}"
        if i==20:
            result += f" probes {sum(work)}/{masks.size}"
        if low:
            result += f" under {low}/{len(counts)}"
        _record(f"g{i:02d}",name,inputs,status,result,obstacle)


if __name__ == "__main__":
    _main()
