import sys
from fractions import Fraction as F
from hashlib import sha256
from math import comb, isqrt
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
from a import _BOUND, _SCALE, _roots, _witness

_Q = 4294967197
_N = 2**98
_P = 10**8
_W = np.array([1, 2, 2, 2] * 32)


def _ceil(v):
    return -(-v.numerator // v.denominator)


def _image(x, path):
    data = path.read_bytes()
    assert sha256(data).hexdigest() == '26c21c37dc5fb67419f36cda8a62251d6ff3e4b95172f709e490a36af42a2b29'
    u = np.frombuffer(data, '<u4')[:4096*128].reshape(8, 512, 128).astype(np.int64)
    b = np.concatenate((-u, u), axis=2)
    z = np.stack([x.reshape(12, -1) @ b[:, :, j+1:j+129][:, :, ::-1].reshape(8, -1).T
                  for j in range(128)], axis=-1) % _Q
    z = np.where(z <= _Q//2, z, z-_Q)
    energy = 0
    for _ in range(7):
        digit = (z + 16) % 32 - 16
        energy += int((_W * digit**2).sum())
        z = (z - digit) // 32
    assert not z.any() and energy == 11047446


def _supports():
    count = np.zeros(32, dtype=object)
    mass = np.zeros(128, dtype=object)
    for k, n in enumerate(_BOUND, 1):
        for h in range(k+1):
            count[h + sum(j < 64 for j in _BOUND[k:])] += comb(min(n, 64), h)*comb(max(n-64, 0), k-h)
        if n:
            mass[:n] += comb(n-1, k-1)
        mass[_BOUND[k:]] += comb(n, k)
    assert count.sum() == _N and mass.sum() == 31*_N
    return count, mass


def _raw(x, cosine):
    count, mass = _supports()
    weight = square = F(1)
    total = F(0)
    for rows, phase in (([0, 3], 20), ([1, 4], 20), ([2, 5], 20), ([7, 8, 9, 10], 14), ([6, 11], 0)):
        z = x[rows]
        law = count
        for _ in rows[1:]:
            law = np.convolve(law, count)
        c = F(int(cosine[phase]), _P)
        d = F(int(cosine[2*phase]), _P)
        powers = [c**i for i in range(len(law))]
        factors = [3 + 4*y + d**i for i, y in enumerate(powers)]
        m = sum(n*(1+a)*(1+b) for n, a, b in zip(law, powers, powers[::-1])) / (4*_N**len(rows))
        weight *= m
        square *= sum(n*a*b for n, a, b in zip(law, factors, factors[::-1])) / (64*_N**len(rows))
        diagonal = 31 * sum(max(int((row**2*np.roll(_W, i)).sum()) for i in range(4)) for row in z)
        lo = c - F(1, _P)
        total += diagonal * (1 + (1-lo*lo)/(2*lo*lo))
        if not phase:
            continue
        pair = [4*c*c / ((1-c*c)*lo**i*(1+lo**(len(law)-1-i))) for i in range(len(law))]
        v = np.concatenate((z, -z), axis=2).sum(axis=0)
        for b, values in enumerate((pair, pair[::-1])):
            inv = F(sum(n*_ceil(a*_P) for n, a in zip(law, values)), _P*_N**len(rows))
            y = sum(np.roll(v, t, axis=1)[:, :128].astype(object)*mass[t] for t in range(64*b, 64*b+64))
            total -= F((y*y*_W).sum(), _N**2)/(inv*m)
    assert weight < F(131, 1000) and square < F(192, 1000)**2
    assert total * weight / 1024 < 181200
    print('weight, square, raw charge', float(weight), float(square), float(total * weight / 1024))


def _shift(z, d):
    return np.roll(np.concatenate((z, -z), axis=-1), d, axis=-1)[..., :128]


def _low(x, cosine):
    assert comb(128, 31)*100 < 154*_N
    rows = [np.unique(z, axis=0, return_inverse=True) for z in x]
    v = x[7, 0]
    assert (x[7:11] == v).all() and (v*v).sum() == 4817
    shifts = np.stack([_shift(v, i) for i in range(256)])
    grid = 100000
    powers = np.array([min(_P, _ceil(F(154*_P, 100) * F(i, grid)**31))
                       for i in range(grid+1)])

    def price(angles, vary=False):
        values = cosine[angles % 640]
        if vary:
            values = values.max(axis=-1)
        s = values.sum(axis=-1)
        return powers[(s*grid + 128*_P-1)//(128*_P)]

    primary = rest = F(0)
    for k in range(1, 9):
        if k >= 2:
            assert int(price(20*(v+k*shifts)).max())**4 * 10**7 <= _P**4
        phases = 20*k*v[:, None] + np.array([-14, 0, 14])
        assert int(price(phases, vary=True))*1000 <= 11*_P
        average = F(0)
        for lag in range(129):
            common = F(int(price(20*k*(v-shifts[lag]))), _P)**4
            if common > F(1, 10**6):
                pairs = np.full((512, 512), _P, dtype=np.int64)
                for j in (*range(7), 11):
                    cells, labels = rows[j]
                    table = price(20*k*(cells[:, None]-_shift(cells, lag)))
                    pairs = (pairs*table[labels[:, None], labels] + _P-1)//_P
                common *= F(int(pairs.sum()), _P*512**2)
            multiplicity = 1 if lag in (0, 128) else 2
            average += common*multiplicity*int(_W @ np.roll(_W, lag))/(2*224**2)
        coefficient = 1/(1-F(int(cosine[10*k]), _P)**2)
        if k < 8:
            coefficient += 1/(1-F(int(cosine[10*(16-k)]), _P)**2)
        sigma = coefficient*F(isqrt(_P**2*average.numerator//average.denominator)+1, _P)
        if k == 1:
            primary = sigma
        else:
            rest += sigma
    assert primary < F(1442, 1000) and rest < F(443, 1000)
    assert primary**2 + rest**2 + 171**2*F(1, 10**7) < F(153, 100)**2
    print('primary, remaining', float(primary), float(rest))


def _joint():
    delta = F(11, 1000)
    sites = 512*224
    low = sites*(F(153, 100)*F(192, 1000) + 171*delta**4)/2
    high = 181200 + sites*(F(131, 1000)*256 + 2*53*5952*delta**3)/1024
    assert 6*F(171, 2)*2**32/_Q + 4 + F(8*7*256, _Q) < F(5171, 10)
    suffix = 11047446 + 192*224 + 4*4817 + 8*224*F(5171, 10)
    p = F(6565, 100000)
    energy = suffix + 86*sites + (low+high)/p
    joint = p*F(9927, 10000)*(1-F(875, 10**6)-31*energy/776026197)
    print('energy upper, joint lower', float(energy), float(joint))
    assert energy < 24974867 and joint > F(1, 12000)
    uncentered = sites*F(153, 100)*F(192, 1000)
    assert 31*(suffix + 86*sites + (uncentered+high)/p) > 776026197


if __name__ == '__main__':
    assert __debug__
    root = Path(sys.argv[1]) / '1'
    source = _witness(root, 1).astype(np.int64)
    cosines = np.array([min(_P, ((abs(a)+2**24)*_P)//_SCALE+1) for a, b in _roots()])
    for j in (14, 20):
        assert (int(cosines[j])-1)*_SCALE <= (_roots()[j][0]-2**24)*_P
    _image(source, root/'setup.bin')
    _raw(source, cosines)
    _low(source, cosines)
    _joint()
