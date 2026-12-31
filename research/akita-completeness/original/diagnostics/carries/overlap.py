from fractions import Fraction as Q
from itertools import accumulate
from math import comb, factorial
from pathlib import Path


assert __debug__

_LINES = {
    4: {384: (8770, 708460), 432: (16955, 1513013)},
    8: {408: (11591, 986607), 432: (15660, 1397820),
        456: (20142, 1877540), 480: (24832, 2407575)},
}


def _check_moments(use_overlap):
    counts = [[comb(n, i) for i in range(n + 1)] for n in range(311)]
    sums = [list(accumulate(row, initial=0)) for row in counts]

    def tail(n, t):
        return sums[n][max(0, min(n + 1, (n - t) // 2 + 1))]

    first_failure = {}
    for n in range(311):
        target = {q: Q(max(a*n-b for a, b in lines.values()), 10**9)
                  for q, lines in _LINES.items()}
        if max(target.values()) <= 0:
            continue
        single = tail(n, 36) + tail(n, 38)
        p = Q(single, 2**n)
        joint = []
        for d in range(n + 1):
            a = n - d
            value = 0
            for i in range(d // 2 + 1):
                v = d - 2*i
                hits = tail(a, 36+v) + tail(a, 38+v)
                if v >= 37:
                    hits += tail(a, 36-v) + tail(a, 38-v) - 2**a
                value += (2 if v else 1) * counts[d][i] * hits
            joint.append(value)
        active = {q for q in target if target[q] > 0}
        for k in range(n, 0, -1):
            for q in sorted(active):
                upper = (p**2/target[q] - p)/127
                allowed = p**2 + (upper-p**2)*Q(127*k,30*n)
                assert upper >= p**2
                moment = sum(w*x**q for w, x in zip(counts[k], joint, strict=True))
                def enough(limit):
                    return (moment * limit.denominator**q <=
                            limit.numerator**q << (k+q*(2*n-k)))
                if k == n and enough(upper):
                    active.remove(q)
                elif use_overlap:
                    assert enough(allowed), (n, q, k)
                else:
                    first_failure.setdefault(q, n)
            if not active or not use_overlap:
                break
            joint = [u+v for u, v in zip(joint, joint[1:])]
        if k == 1 and active and use_overlap:
            assert joint == [single**2]
    return first_failure


def _layout(name, side):
    def keep(j):
        return j % 128 < 64 if side is None else (j // 8) % 2 == side

    r = [0]*512
    b = [0]*512
    for group in range(8):
        for plane in range(2):
            total = 0
            for i in range(128):
                raw = (448+128*group+i) % 1024
                j = (3*raw+plane) % 512
                capped = plane == 0 and (name == 'all' or group == 1)
                if keep(j) or (side is not None and capped):
                    entries = 24 if capped else 48
                    r[j] += entries
                    total += entries
            assert total <= 64*48
    for j in range(512):
        if keep(j):
            b[j] = 288 if j < 80 else 240
            assert 6*512+j+512*(b[j]//48-1) < 5712
    return r, b


def _check():
    folder = Path(__file__).resolve().parents[2] / 'l3'
    tables = {n: dict(tuple(map(int, line.split()))
                      for line in (folder / f'direct{n}.txt').read_text().splitlines())
              for n in (11,12)}
    offsets = [0]*80+[8500]*96+[17000]*64+[12000]*96+[3500]*160+[12000]*16

    def price(entries, n, offset):
        return Q(sum(tables[n][50*((196*k+d+49)//50)]
                     for k,d in zip(entries,offset,strict=True)), 512*10**9)

    e = Q(2718,1000)
    assert e < sum(Q(1,factorial(i)) for i in range(7))
    def check_layout(name, q, side):
        r,b = _layout(name,side)
        assert max(r) <= 192
        assert price(r,11,[0]*512) < Q(15,1000)
        assert price(r,12,[7200]*512) < Q(1,10)
        assert price(b,11,[0]*512) < Q(297,1000)
        assert price(b,12,[4000]*512) < Q(592,1000)
        assert price(b,12,offsets) < Q(776,1000)
        s = Q(0)
        for u,v in zip(r,b,strict=True):
            if v:
                a,c = _LINES[q][u+v]
                s += Q(31*(u+v)*a-128*c,10**9)
        p = (q/(s*e))**q
        exhaustion = (1-p)**4096
        if side is None:
            assert p < (Q(128,10**6) if name == 'one' else Q(91,10**4))
            assert exhaustion > (Q(59,100) if name == 'one' else Q(1,2**54))
        else:
            assert p < (Q(236,10**6) if name == 'one' else Q(1375,10**5))
            assert exhaustion > (Q(38,100) if name == 'one' else Q(1,2**82))
            assert 2*48*196-13440 < 2*3194
        print(name, side, s, float(p), float(exhaustion), float(1-40*p))
        assert Q(985,1000)*Q(703,1000)-2*p > Q(66,100)

    for name, q in [('one',8), ('all',4)]:
        for side in (None, 0, 1):
            check_layout(name, q, side)


def _low_alphabet():
    differences = {(x-y) % 16 for x in (0,7,-7) for y in (0,7,-7)}
    assert not any((x+8) % 16 in differences for x in differences)
    n = 64*128
    term = count = 1
    for i in range(1,38*n//100+1):
        term = term*(n+1-i)//i
        count += term
    q = 4294967197
    assert (2**32)**2048*count*2**340 < q**2048*2**n
    assert (Q(1,2**128)/Q(996,1000)+
            2*(Q(1,2**129)+Q(1,2**170))/Q(995,1000)) < Q(1,2**126)


if __name__ == '__main__':
    _low_alphabet()
    print('full overlap first failure',_check_moments(False))
    assert not _check_moments(True)
    _check()
