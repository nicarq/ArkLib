from itertools import product

import numpy as np

_lo, _hi = -15, 13


def _record(*fields):
    assert len(fields) == 6 and fields[3] in {"bound", "exact", "diagnostic", "refuted"}
    assert all(isinstance(f,str) and f.strip() and "\n" not in f and "\t" not in f for f in fields)
    print("\t".join(fields))


def _signs():
    return np.array(list(product((-1,1), repeat=8)), dtype=np.int64)


def _matrix(x, offsets=(1,2,3,1)):
    assert x.shape == (4,4,4)
    rows = []
    for row, offset in zip(x, offsets, strict=True):
        y = np.roll(row, offset, axis=-1)
        y[:,:offset] *= -1
        rows.extend((row.ravel(), y.ravel()))
    return np.stack(rows,axis=1).astype(np.int64)


def _panel():
    k = np.arange(64,dtype=np.int64).reshape(4,4,4)
    sparse = np.zeros_like(k)
    sparse[:,0,0] = [6,7,6,5]
    sparse[1,1,1] = -6
    tied = np.ones_like(k)
    tied[:, :, :] = np.array([4,-4,4,-4])[:,None,None]
    x = np.random.default_rng(318061).integers(-7,8,k.shape)
    return {
        "zero": _matrix(0*k),
        "sparse": _matrix(sparse, (1,1,1,1)),
        "tied": _matrix(tied, (2,2,2,2)),
        "shifted": _matrix(tied),
        "regular": _matrix(x//2),
        "dense": _matrix(x),
        "edge": _matrix((5*k+3*k**2+7)%17-8),
        "blocked": _matrix((k%3-1)*8),
    }


def _pack(x):
    a,b,c,d = np.moveaxis(x,-1,0)
    return np.stack((a,b+d,c,d-b),axis=-1)


def _digit(x):
    return (x+8)%16-8


def _fold(y,offset):
    low = _digit(y)
    middle = (y-low)//16
    x = np.stack((low,_digit(middle),(middle-_digit(middle))//16,offset))
    x[:3] = x[:3].transpose(1,0,2).reshape(3,4,4)
    return _matrix(_pack(x))


class _World:
    def __init__(self, u, x, offset):
        self.u = u
        self.x = x
        self.offset = offset
        signs = _signs()
        self.raw = signs @ _matrix(x).T
        self.ok = ((-150 <= self.raw)&(self.raw<=126)).all(axis=1)
        self.cube = np.stack([_fold(y.reshape(4,4),offset) for y in self.raw])
        response = self.cube @ signs.T
        self.pass3 = ((response>=_lo)&(response<=_hi)).all(axis=1)
        self.p = self.pass3.mean(axis=1)
        self.later = (response[:,u,:] + response[:,15-u,:] + 3*u) % 17


def _worlds():
    ans = {}
    k = np.arange(64,dtype=np.int64).reshape(4,4,4)
    j = k[0]
    for u in range(8):
        t = (k*(2*u+1)+k*k+u**2)%17 - 8
        x = (0*k,4*(1-2*(k//16%2)),(k%3-1)*3, t//3, t//2, t//2, t//2, t)[u]
        offset = _digit(x.sum(axis=0) + u*(j*j+3*j+7))
        ans[f"u{u}"] = _World(u,6*x,offset//2)
    return ans
