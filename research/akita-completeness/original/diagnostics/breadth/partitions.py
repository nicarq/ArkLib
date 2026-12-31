from fractions import Fraction
from itertools import combinations

import numpy as np

from law import _signs, _worlds
from pairs import _features


def _determined(g, extra):
    basis = {}
    for row,target in zip(_features(g, extra).T, np.maximum(0,32-5*g.sum(1)),strict=True):
        r = {j:Fraction(int(row[j])) for j in np.flatnonzero(row)}
        b = Fraction(int(target))
        while r:
            j = min(r)
            v = r[j]
            if j not in basis:
                basis[j] = {k:x/v for k,x in r.items()},b/v
                break
            eq, cost = basis[j]
            b -= v*cost
            for k,x in eq.items():
                y = r.get(k,0) - v*x
                if y:
                    r[k] = y
                else:
                    r.pop(k,None)
        else:
            if b:
                return False
    return True


def _run():
    signs = _signs()
    worlds = list(_worlds().values())
    print('signs','pair_gaps','extra_gaps',sep='\t')
    gaps = [0,0]
    for i,j in combinations(range(8),2):
        groups = (signs[:,i]+1)+(signs[:,j]+1)//2
        one_hot = np.eye(4,dtype=int)[groups]
        misses = [[],[]]
        for w in worlds:
            x = np.minimum(7,w.pass3[w.ok]@one_hot)
            g = np.unique(x,axis=0)
            for extra in (0,1):
                if not _determined(g,extra):
                    misses[extra].append(str(w.u))
                    gaps[extra] += 1
        assert set(misses[1]) <= set(misses[0])
        print(f'{i},{j}',*(','.join(m) or '-' for m in misses),sep='\t')
    assert gaps == [56,49]


if __name__ == '__main__':
    _run()
