from collections import Counter

import numpy as np

from law import _hi, _lo, _panel, _signs, _worlds


def _responses(x):
    s = _signs()
    values = []
    for c in range(4):
        for site in range(4):
            terms = []
            for row,off in enumerate((1,2,3,1)):
                at = site-off
                terms.extend([x[row,c,site], x[row,c,at%4]*(1 if at>=0 else -1)])
            values.append(sum(v*s[:,j] for j,v in enumerate(terms)))
    return np.stack(values,axis=1)


def _panel_check():
    s = _signs()
    assert len(set(map(tuple,s))) == 256
    counts = []
    for key,a in _panel().items():
        z = s @ a.T
        n = int(((z>=_lo)&(z<=_hi)).all(axis=1).sum())
        print(key, n)
        counts.append(n)
    assert counts == [256,169,132,84,157,0,4,12]


def _selection():
    n = 256
    den = n**4096
    fresh = selected = miss = bill = late = stopped = kept = 0
    tally = Counter()
    worlds = _worlds()
    assert len(worlds) == 8
    for name,w in worlds.items():
        assert np.array_equal(_responses(w.x),w.raw)
        n2 = int(w.ok.sum())
        stop2 = (n-n2)**4096
        weight2, remainder = divmod(den-stop2,n2)
        assert not remainder
        stopped += stop2*den*n*16
        for i in np.flatnonzero(w.ok):
            passed = w.pass3[i]
            m = int(passed.sum())
            tally[m] += 1
            loss = (n-m)**4096
            price = max(0,n-40*m)
            cap = max(loss*n,price*den)
            selected += weight2*price*den*16
            fresh += price
            miss += weight2*loss*n*16
            bill += weight2*cap*16
            assert cap + min(den*n-loss*n,40*m*den) == den*n
            if m:
                weight3,r = divmod(den-loss,m)
                assert not r
                cost = int(w.later[i,passed].sum())
                late += weight2*weight3*cost*n
                kept += weight2*min(weight3*n,40*den)*cost
        print(name,n2,len(set(map(tuple,w.raw[w.ok]))))
    scale = 8*den**2*n*16
    assert sum(tally.values()) == 1756 and tally[0] == 74
    assert sum(v for k,v in tally.items() if 0 < 40*k < n) == 333
    assert miss+late <= bill+kept <= scale-stopped
    assert selected <= bill and fresh*scale <= selected*8*n*n
    print('fresh shortfall',fresh,'/',8*n*n)
    for label,v in [('selected shortfall',selected),('exhaustion',miss),('bill',bill),
                    ('with continuation',miss+late),('retained total',bill+kept)]:
        print(label, v*10**12//scale,'trillionths rounded down')


if __name__ == '__main__':
    _panel_check()
    _selection()
