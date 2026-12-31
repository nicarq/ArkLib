import sys
from math import comb
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from direct_baseline import L3, Q, SCALE
from low_ceiling import _convex

assert __debug__


def _check():
    slots = [5*((256*t+29)//30) for t in range(8)]
    assert slots == [0,45,90,130,175,215,260,300]
    assert all(256*t <= 6*s and 6*s + 6 <= 256*(t+1) for t,s in enumerate(slots))
    assert slots[-1] < 2560 and 2**87 <= comb(64,31)*comb(33,10)
    assert pow(4294967197,1024,4096) == 1 and pow(4294967197,512,4096) != 1
    sources = [(15808 + i) % 1024 for i in range(8*128)]
    assert sorted(sources) == list(range(1024))
    assert np.all(np.bincount([3*c % 512 for c in sources]) == 2)
    energy = np.arange(172033,dtype=np.int64)
    for n in (11,12):
        pairs = np.loadtxt(L3 / f"direct{n}.txt",dtype=np.int64)
        assert np.array_equal(pairs[:,0],50*np.arange(len(pairs)))
        raw, rounded = _convex(pairs[:,1])
        assert np.all(10*np.minimum(SCALE,raw) >= 296*(energy-650))
        assert np.all(np.minimum(SCALE,rounded) - 1 >= 1054*(energy-650))
    low = Q(43,2) - Q(1,50) - Q(42,5000)
    after = 448*(low-64*Q(47198061,10**10))
    common = Q(488,512) * (after-650) * (1-Q(2,2**149)-Q(1,2**155)) / SCALE
    assert Q(296,10)*common > Q(1,4096)
    assert 1054*common > Q(1,128)
    print("raw and convex first-moment floors in billionths",
          int(Q(296,10)*common*SCALE), int(1054*common*SCALE))


if __name__ == "__main__":
    _check()
