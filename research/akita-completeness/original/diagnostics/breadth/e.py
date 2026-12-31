from fractions import Fraction as _Q
from math import isqrt as _isqrt

import numpy as np
from scipy.optimize import linear_sum_assignment as _assign, linprog as _lp

from law import _hi, _lo, _panel, _record, _signs

_s = _signs()
_n, _d = _s.shape
_x = np.arange(_n)
_deg = np.array([int(i).bit_count() for i in _x])
_w = 1 - 2 * (_deg[_x[:,None] & _x] % 2)
_low = _deg <= 2
_basis = _w[:, _low]


def _ceil(q):
    return -(-q.numerator // q.denominator)


def _inertia(a):
    a = a.astype(object)
    scale = 1
    for r in range(len(a)):
        pos = np.flatnonzero(a.diagonal() > 0)
        if not len(pos):
            return r
        k = pos[0]
        a[[0,k]] = a[[k,0]]
        a[:,[0,k]] = a[:,[k,0]]
        pivot = a[0,0]
        b = pivot*a[1:,1:] - a[1:,:1]*a[:1,1:]
        assert (b % scale == 0).all()
        a, scale = b // scale, pivot
    return _basis.shape[1]


def _minorant(f,g):
    mom = f @ _basis
    fit = _lp(-mom, A_ub=_basis, b_ub=g, bounds=(-1,1))
    assert fit.success
    coeff = np.rint(fit.x*10**6).astype(np.int64)
    coeff[0] -= (_basis @ coeff - g*10**6).max()
    assert (_basis @ coeff <= g*10**6).all()
    return _Q(int(mom @ coeff),10**6)


def _transport(f,g):
    a = np.indices((16,16)).reshape(2,-1)
    bins = np.vstack([np.eye(16,dtype=int)[i].T for i in a])
    sums = bins @ g
    fit = _lp(f,A_eq=bins,b_eq=sums,bounds=(0,1))
    assert fit.success
    prices = np.rint(fit.eqlin.marginals).astype(np.int64)
    return int(prices @ sums - np.maximum(prices @ bins - f,0).sum())


def _parity(f,g):
    cells = np.zeros(_n,dtype=int)
    for _ in range(3):
        def _price(mask):
            groups = 2*cells + (_w[:,mask] > 0)
            values = np.zeros(2*int(cells.max())+2,dtype=int)
            np.add.at(values,groups,f+g-1)
            return int(values.clip(min=0).sum())
        chosen = max(range(1,_n),key=_price)
        cells = 2*cells + (_w[:,chosen] > 0)
    return _price(0)


def _opposed(a,b):
    return sum(min(int((k*a).clip(min=0).sum()), int((-k*b).clip(min=0).sum()))
               for k in (1,-1))


def _martingale(f,g):
    v = _Q(int(f.sum()*g.sum()),_n)
    for j in range(_d):
        size = 1 << j
        a,b = (np.diff(h.reshape(-1,2,size).sum(axis=2),axis=1).ravel() for h in (f,g))
        v -= _Q(_opposed(a,b),2)
    return v


def _rotate(f,g):
    p = (_x*2)%_n + (_x >> (_d-1))
    gap = min(int((h > h[p]).sum()) for h in (f,g))
    y = _x
    label = _x
    for _ in range(1,_d):
        y = p[y]
        label = np.minimum(label,y)
    a,b,c = (np.bincount(label[h>0],minlength=_n)
             for h in (f,g,np.ones(_n)))
    mixed = sum(_Q(int(i*j),int(k)) for i,j,k in zip(a,b,c) if k)
    return mixed - _Q(gap*sum(min(i,_d-i) for i in range(_d)),_d)


def _edges(f,g):
    v = 0
    for j in range(_d):
        y = _x ^ (1 << j)
        lo = _x < y
        v += int(f @ g[y]) - _opposed((f-f[y])[lo],(g-g[y])[lo])
    return _Q(v,_d)


def _anf(h):
    h = h.copy()
    for j in range(_d):
        top = _x[(_x >> j) % 2 == 1]
        h[top] ^= h[top ^ (1 << j)]
    return np.flatnonzero(h)


def _reed_muller(f,g):
    support = (_anf(f)[:,None] | _anf(g)).ravel()
    odd = np.flatnonzero(np.bincount(support)%2)
    return 0 if not len(odd) else 1 << (_d-int(_deg[odd].max()))


def _tilts(a,f,g):
    energy = ((_s @ a.T + 1)**2).sum(axis=1)
    weight = 1 + (21 - energy//80).clip(min=0)
    total = int(weight.sum())
    mass = max(0,int(weight @ f + weight @ g)-total)
    best = np.cumsum(np.sort(weight)[::-1])
    yield int(np.searchsorted(best,mass))+1 if mass else 0
    yield _Q(mass**2, int(weight @ weight))
    if not mass:
        yield 0
        return
    den = 1
    for v in weight.tolist():
        den *= v**v
    left = mass**mass * (total-mass)**(total-mass)
    for k in range(1,_n+1):
        if k*total >= _n*mass or left <= den*k**mass*(_n-k)**(total-mass):
            yield k
            return
    raise AssertionError


def _collision(u,v):
    levels = np.array([u[_deg==j] @ v[_deg==j] for j in range(7)])
    distances = np.array([_w[(_deg == j).nonzero()[0][0]] for j in range(_d+1)])
    kernels = np.stack([distances[:,_deg==j].sum(axis=1) for j in range(7)],axis=1)
    target = np.eye(1,_d+1,dtype=int)[0]
    fit = _lp(-levels,A_ub=kernels,b_ub=target,bounds=(-1,1))
    assert fit.success
    coeff = np.rint(fit.x*10**6).astype(np.int64)
    coeff[0] -= int((kernels@coeff-target*10**6).max())
    assert (kernels@coeff<=target*10**6).all()
    return _Q(int(coeff @ levels),10**6)


def _probe(f,g):
    plus = _w[:,-1] > 0
    discrepancy = min(int((f != f[_x ^ (1<<j)]).sum() + (g != g[_x ^ (1<<j)]).sum())//2
                      for j in range(_d))
    return 2*int(f[plus] @ g[plus]) - discrepancy


def _permutation(f,g):
    a,b = f.reshape(16,16),g.reshape(16,16)
    v = 0
    sizes = b.sum(axis=1)
    for count in np.unique(sizes):
        idx = sizes == count
        profiles = np.unique(b[idx], axis=0,return_counts=True)
        pool = np.repeat(profiles[0],profiles[1],axis=0)
        cost = a[idx] @ pool.T
        i,j = _assign(cost)
        chosen = cost[i,j]
        delta = cost - chosen[:,None]
        prices = np.zeros(len(j),dtype=int)
        for _ in j:
            prices = (delta + prices[j,None]).min(axis=0)
        assert (chosen[:,None] - prices[j,None] + prices <= cost).all()
        v += int(chosen.sum())
    return v


def _harris(f,g):
    def _slack(h):
        diffs = [np.diff(h.reshape(-1,2,1<<j),axis=1) for j in range(_d)]
        return np.array([int(t.min()<0) for t in diffs])
    af,ag = (_w[:,1 << np.arange(_d)] @ _slack(h) for h in (f,g))
    return _Q(int(f.sum()*g.sum()),_n) + _Q(int(af@g + ag@f),2) - _Q(int(af@ag),4)


def _screen(a):
    z = _s @ np.unique(a,axis=0).T
    events = (_lo<=z)&(z<=_hi)
    f,g = (events[:,i::2].all(axis=1).astype(np.int64) for i in (0,1))
    u,v = f @ _w,g @ _w
    p,q = u[~_low],v[~_low]
    base = int(u[_low] @ v[_low])
    tails = [int(_n*t[0] - t[_low] @ t[_low]) for t in (u,v)]
    energy = tails[0]*tails[1]
    noise = _isqrt(energy)
    yield _Q(base - noise - int(noise*noise < energy),_n)
    yield _Q(base + int(np.sort(p) @ np.sort(q)[::-1]),_n)
    yield _inertia(_basis.T @ ((f+g-1)[:,None]*_basis))
    yield _minorant(f,g)
    yield _transport(f,g)
    yield _parity(f,g)
    yield _martingale(f,g)
    yield _rotate(f,g)
    split = (f != f[::-1]) & (g != g[::-1])
    yield int(f @ g[::-1]) - int(split.sum())//2
    yield _edges(f,g)
    yield _reed_muller(f,g)
    yield int((u%7) @ (v%7))*pow(_n,-1,7)%7
    yield from _tilts(a,f,g)
    yield _collision(u,v)
    yield _probe(f,g)
    yield _permutation(f,g)
    yield _harris(f,g)
    proxy = (_basis @ (u[_low]+v[_low]) >= _n).astype(np.int64)
    yield int((proxy @ f) + (proxy @ g) - proxy.sum())
    yield _Q(int(f.sum()*g.sum()),_n)
    transform = np.kron(np.eye(2,dtype=int),_w[:4,:4])
    b = a @ transform
    assert (b @ b.T == 4*a @ a.T).all()
    y = _s @ b.T
    yield int(((2*_lo <= y)&(y<=2*_hi)).all(axis=1).sum())


_methods = [
    ("Walsh residual norm","quadratic coefficients and block sizes","two group spectra through degree two"),
    ("Walsh tail rearrangement","unlabelled high coefficients and labelled low ones","full tail histograms"),
    ("Positive Gram pivots","degree four sign moments","few dimensions yield few certified atoms"),
    ("Quadratic Walsh minorant","G constraints and degree two F moments","separate a quadratic over every failed G sign"),
    ("Half sign transport","F and both half margins of G","exponential half tables"),
    ("Greedy parity conditioning","three sequential binary parity cuts","conditional counts for many parities"),
    ("Exposure martingale","signed child differentials by depth","prefix count variation at each depth"),
    ("Cyclic orbit mixing","orbit counts and rotation defects","rotation invariance rarely exact"),
    ("Antipodal transfer","reflected overlap and doubly split pairs","reflected overlap may equal original problem"),
    ("Cube edge identity","one flip cross counts and directional changes","off diagonal overlaps"),
    ("Boolean polynomial distance","two algebraic normal forms","union convolution and high degree"),
    ("Modular spectral contraction","Walsh coefficients modulo seven","at most six certified atoms"),
    ("Sorted density inversion","energy weight histogram and weighted margins","weighted group counts"),
    ("Density second moment","squared weights and weighted margins","concentrated density loses mass"),
    ("Binary divergence inversion","weight entropy and weighted margins","large entropy cost for rare favorable signs"),
    ("Hamming collision minorant","six cross levels of nonconstant signs","degree six still lacks fine distance resolution"),
    ("Even parity quadrature","half cube joint pass and individual influences","half cube still exponential"),
    ("Exchangeable profile assignment","F and G row profiles grouped by size","full rows and exponential assignment"),
    ("Monotone linear correction","negative edge existence and linear coefficients","large price for any negative edge"),
    ("Quadratic threshold selector","block Walsh predictor and its two cross counts","need actual predictor errors"),
    ("Positive block association","two block means","counterexample to positive correlation"),
    ("Gram preserving rotation","same response Gram matrix under two Hadamard blocks","covariance fails to identify the law"),
]


def _main():
    truth, bounds = [], []
    for a in _panel().values():
        y = _s @ a.T
        truth.append(int(((_lo<=y)&(y<=_hi)).all(axis=1).sum()))
        bounds.append(list(_screen(a)))
    for i,((name,inputs,limit),values) in enumerate(zip(_methods,zip(*bounds,strict=True),strict=True),1):
        fails = [j for j,(v,t) in enumerate(zip(values,truth,strict=True)) if v>t]
        assert bool(fails) == (i>20), (name,fails)
        counts = [max(0,_ceil(v)) for v in values]
        scores = ','.join(f'{v}/{t}' for v,t in zip(counts,truth,strict=True))
        _record(f'e{i:02d}',name,inputs,'refuted' if fails else 'bound',scores,limit)


if __name__ == '__main__':
    _main()
