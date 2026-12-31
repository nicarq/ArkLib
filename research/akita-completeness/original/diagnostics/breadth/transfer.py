import sys
from functools import lru_cache

import numpy as np

from law import _hi, _lo, _signs, _worlds


def _case(team, matrix, y):
    if team == 'a':
        from a import _families
        for mask in _families(matrix):
            assert (mask <= ((y>=_lo)&(y<=_hi)).all(axis=1)).all()
            yield int(mask.sum())
    elif team == 'b':
        from b import _costs
        for cost in _costs(matrix,y,(y < _lo)|(y > _hi)):
            yield max(0,256-int(cost))
    elif team == 'c':
        from c import _check
        yield from _check(matrix)[3]
    elif team == 'd':
        from d import _methods
        for fn,*_ in _methods:
            yield fn(matrix)[0]
    elif team == 'e':
        from e import _ceil, _screen
        for cost in _screen(matrix):
            yield max(0,_ceil(cost))
    else:
        raise ValueError(team)


def _transfer(team):
    @lru_cache(maxsize=None)
    def _counts(data):
        matrix = np.frombuffer(data,dtype=np.int64).reshape(16,8)
        y = _signs()@matrix.T
        return list(_case(team,matrix.copy(),y))

    truth = []
    estimates = []
    for w in _worlds().values():
        for a in np.flatnonzero(w.ok):
            target = int(w.pass3[a].sum())
            result = _counts(w.cube[a].tobytes())
            assert len(result) == 22
            for i,v in enumerate(result,1):
                name = f'{team}{i:02d}'
                if name not in {'b12','e21','e22'}:
                    assert 0 <= v <= target,(w.u,a,name,v,target)
                if team == 'd':
                    assert v == target,(w.u,a,name,v,target)
            truth.append(target)
            estimates.append(result)
    t = np.array(truth)
    assert len(t)==1756 and np.maximum(0,256-40*t).sum()==60952
    for i,vals in enumerate(np.array(estimates,dtype=np.int64).T,1):
        print(f'{team}{i:02d}',int((vals>t).sum()),int((vals==t).sum()),int((vals>=7).sum()),
              int(np.maximum(0,256-40*vals).sum()),sep='\t')


if __name__ == '__main__':
    _transfer(sys.argv[1])
