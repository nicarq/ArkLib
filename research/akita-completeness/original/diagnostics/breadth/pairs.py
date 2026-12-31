from fractions import Fraction
from itertools import combinations

import numpy as np
from scipy.optimize import LinearConstraint, linprog, milp

from law import _worlds


def _features(g, extra):
    blocks = [np.eye(64,dtype=int)[8*g[:,i]+g[:,j]] for i,j in combinations(range(4),2)]
    if extra:
        y = g[:,:3]
        blocks.extend([(y<=1).all(axis=1)[:,None],y.min(axis=1)[:,None]])
    return np.hstack(blocks).T


def _optimal(x, local=False, extra=False):
    g,t = np.unique(x, axis=0, return_counts=True)
    if not local:
        g = np.indices((8,)*4).reshape(4,-1).T
        t = np.bincount(x@[512,64,8,1],minlength=len(g))
    a = _features(g,extra)
    b = a@t
    usable = ~a[b==0].any(axis=0)
    assert not t[~usable].any()
    a = a[b>0][:,usable]
    b = b[b>0]
    h = np.maximum(0,32-5*g[usable].sum(1))
    res = linprog(-h,A_eq=a,b_eq=b)
    assert res.success
    w = np.array([Fraction(float(-q)).limit_denominator(10**6) for q in res.eqlin.marginals])
    potential = w@a
    assert (potential >= h).all()
    top = w@b
    assert top.denominator == 1
    if h@t[usable] == top:
        return int(top)
    z = np.rint(res.x).astype(int)
    if not np.array_equal(a@z,b) or h@z!=top:
        free = potential == h
        z = np.zeros(len(h),dtype=int)
        match = milp(np.zeros(int(free.sum())),integrality=1,
                     constraints=LinearConstraint(a[:,free],b,b))
        assert match.success
        z[free] = np.rint(match.x).astype(int)
    assert (z>=0).all() and (z<=len(x)).all() and np.array_equal(a@z,b) and h@z==top
    return int(top)


def _run():
    cases = []
    for w in _worlds().values():
        x = np.minimum(7,w.pass3[w.ok].reshape(-1,4,64).sum(2))
        cases.append(x)
    print('setup','truth','pairs','possible','extra',sep='\t')
    rows = []
    for i,x in enumerate(cases):
        row = (int(np.maximum(0,32-5*x.sum(1)).sum()), _optimal(x),
               _optimal(x,True), _optimal(x,True,True))
        print(i,*row,sep='\t',flush=True)
        rows.append(row)
    totals = list(map(sum,zip(*rows)))
    print('separate',*totals,sep='\t')
    assert totals == [7619,8100,7630,7619],totals
    pooled = _optimal(np.vstack(cases))
    assert pooled == 8362
    print('pooled',totals[0],pooled,'-','-',sep='\t')


if __name__ == '__main__':
    _run()
