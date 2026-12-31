import sys
from pathlib import Path
from random import Random

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from direct_baseline import L3, SCALE
from low_ceiling import _convex, _digits
from physical import later

assert __debug__


def _costs(root, tables):
    x = np.fromfile(root / "prefix.i8",np.int8).reshape(30,1024,128)
    assert abs(x.astype(np.int32)).max() <= 16
    tape = np.fromfile(root / "third.i8",np.int8).reshape(5904,128).astype(np.int32)
    d = np.array([(tape[3072+j::512]**2).sum() for j in range(512)])
    raw, convex = tables
    w = np.tile([1,2,2,2],32)
    rng = Random(69)
    y = np.empty((1024,128),dtype=np.int16)
    results = []
    small = np.array([1]*80+[0]*432)
    for _ in range(128):
        y.fill(0)
        for row in x:
            for k,v in enumerate(later(rng.getrandbits(129))):
                if v:
                    y[:,k:] += v*row[:,:128-k]
                    y[:,:k] -= v*row[:,128-k:]
        if not (-2184 <= y.min() and y.max() <= 1911):
            results.append([0]*4)
            continue
        cells = (_digits(y)**2).reshape(6,512,128).astype(np.int32)
        e = d+(cells@w).sum(axis=0)
        prices = [int(raw[small,e].sum())*224]
        for shifts in ([0]*6,[20*r for r in range(6)]):
            total = sum(np.roll(row,s,axis=1) for s,row in zip(shifts,cells,strict=True))
            prices.append(int((convex[small[:,None],d[:,None]+224*total]@w).sum()))
        total = np.zeros((512,224),dtype=np.int32)
        for row in cells:
            total.sort(axis=1)
            total += np.sort(np.repeat(row,w,axis=1),axis=1)[:,::-1]
        assert np.array_equal(total.sum(axis=1),e-d)
        prices.append(int(convex[small[:,None],d[:,None]+224*total].sum()))
        assert min(prices[1:]) >= prices[0]
        results.append(prices)
    return list(zip(*results,strict=True))


def _check(root):
    tables = []
    for n in (11,12):
        t = np.loadtxt(L3 / f"direct{n}.txt",dtype=np.int64)[:,1]
        tables.append(_convex(t))
    raw,convex = [np.stack([a,b]) for a,b in zip(*tables,strict=True)]
    assert max(raw.max(),convex.max()) * 512 * 224 < 2**63
    denominator = 512*224*SCALE
    for name in ("0","1"):
        rows = _costs(root/name,(raw,convex))
        for label,costs in zip(("direct","aligned","20","sorted"),rows,strict=True):
            credit = sum(min(denominator,max(0,40*c-39*denominator)) for c in costs)
            print(name,label,"sum, max, crossings, shortfall numerator",sum(costs),max(costs),
                  sum(40*c > 39*denominator for c in costs),credit,flush=True)


if __name__ == "__main__":
    _check(Path(sys.argv[1]))
