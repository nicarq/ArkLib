import sys
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from d import MASS, P, _cosine, _distances, _rates, _spectrum, exp_up, up

assert __debug__

_CASES = (
    (2, 46, 4, (3330, 716, 381, 141, 98, 81), 11547),
    (2, 50, 16, (6084, 1583, 475, 466, 68, 191), 21774),
    (2, 54, 37, (9190, 2439, 679, 740, 84, 296), 33010),
    (4, 40, 2, (1586, 341, 182, 67, 47, 39), 5500),
    (4, 44, 7, (2076, 447, 238, 88, 61, 51), 7202),
    (6, 38, 3, (1868, 402, 214, 79, 55, 45), 6480),
    (6, 42, 9, (2434, 524, 278, 103, 72, 59), 8442),
    (8, 38, 7, (2554, 549, 292, 108, 75, 62), 8856),
    (8, 42, 14, (3087, 664, 353, 131, 91, 75), 10705),
    (8, 46, 22, (3481, 739, 371, 170, 119, 62), 12027),
    (8, 50, 32, (3851, 823, 386, 187, 117, 34), 13216),
)


def _coverage():
    columns = Counter(6*j//256 for j in range(2560) if 6*j//256 == (6*j+5)//256)
    assert columns == Counter({t: 42 for t in range(60)})
    blocks = Counter()
    for b in range(1024):
        row, length = Counter((16768+11*b+i)//256 for i in range(11)).most_common(1)[0]
        assert length >= 6
        if row < 109:
            blocks[row] += 1
    assert min(blocks) == 65
    assert 2560-columns.total()+8*max(columns.values()) == 376
    assert 1024-blocks.total()+8*max(blocks.values()) == 204
    for rows, count, expected in ((columns, 2560, [2267, 2309, 2351, 2393, 2435, 2477, 2519]),
                                  (blocks, 1024, [909, 933, 956, 979, 1002])):
        groups = [sorted(n for t, n in rows.items() if t % 8 == i) for i in range(8)]
        bounds = [count+1-min(sum(v[:len(v)-k]) for v in groups) for k in range(min(map(len, groups)))]
        assert bounds == expected
        print(bounds)


@cache
def _law(m):
    assert comb(126, 31) < MASS <= comb(127, 31) and m % 2 == 0
    if m == 2:
        return _distances()
    weights = Counter()
    for j in range(m+1):
        count = comb(m, j)*31**j*96**(m-j)
        for k in ((j-1, j+1) if j % 2 else (j,)):
            for i in range(k+1):
                weights[(k-2*i)**2] += count*comb(k, i)*2**(m+1-k-j%2)
    scale = 127**m*2**(m+1)
    assert weights.total() == scale
    cap = 50*m
    unit = P**3
    masses = [unit]+[0]*cap
    for _ in range(127):
        result = [0]*(cap+1)
        for step, count in weights.items():
            for i, mass in enumerate(masses):
                result[min(cap, i+step)] += count*mass
        masses = [up(a, scale) for a in result]
    factor = Q(comb(127, 31), MASS)**m / unit
    return [a*factor for a in masses]


def _moments(m, a, rates, size):
    c = _spectrum(a)
    moments = [sum(c)**2*P]*size
    for h in range(128//m):
        for k in range(128//m-h):
            weight = c[h]*c[k]
            base = exp_up(-rates[2*m*(h+k)]*(h*h+k*k))
            power = P
            for w in range(1, size):
                power = up(power*base, P)
                moments[w] -= weight*(P-power)
    return [Q(up(v, P*P), P) for v in moments]


def _tails():
    rates = _rates()
    density = Q(2**32, 2**32-99)**2048
    passage = 1-Q(47198061, 10**10)
    error = 60*Q(1, 2**128)/(1-Q(32792826, 10**10)) + Q(1, 2**320)
    for m, s, bits, a, slope in _CASES:
        assert min(*a, slope) >= 0
        beta = min(_cosine(z+128, a, 0)+Q(slope*(s-((z+136)//16 % 16-8)**2), 1000000)
                   for z in range(256))
        masses = _law(m)
        moments = _moments(m, a, rates, 2*len(masses))
        cost = sum(p*(moments[w]*moments[2*w]**3)**16 for w, p in enumerate(masses))
        charge = cost*density*Q(exp_up(-beta), P)**128/passage
        assert charge+error < Q(1, 2**bits)
        print(m, s, bits)


if __name__ == "__main__":
    _coverage()
    _tails()
