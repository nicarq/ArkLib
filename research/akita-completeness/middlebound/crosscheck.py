"""Check the orbit sums with direct matrices and the cubic cost by histogram convolution."""
from functools import cache
from pathlib import Path
import subprocess
import sys

import numpy as np

from records import NAMES, read, support
from shifted_cosine import loss, shifted, source, third_gain, weighted_sites
from replay import price_pairs
from harmonic_mean import FACTOR, W, chi_theta


@cache
def upper(index):
    unit = 2**54
    k = index << 25
    val = unit-k+(k*k+2*unit-1)//(2*unit)
    for _ in range(14):
        val = (val**2+unit-1)//unit
    return (10**9*val+unit-1)//unit


def rows(pair):
    n = np.arange(128)
    delta = n[:, None]-n[None, :]
    signed = pair[:, :, delta]*np.where(delta < 0, -1, 1)
    return signed.transpose(1, 2, 0, 3).reshape(256, 30, 128)


def direct(a):
    x = a.reshape(256, -1).astype(float)
    p = np.tile([2455]*121+[2400]*2+[2050]*3+[900, 0], 30)
    r = p*np.tile([7]*126+[12, 0], 30)
    def dot(left, right, rates):
        return ((left*rates) @ right.T).astype(np.int64)
    gram = dot(x, x, p)
    quad = dot(x*x, x*x, r)
    cube = dot(x*x*x, x, r)
    def diag(m):
        return np.diag(m)[:, None]+np.diag(m)
    def total(match):
        out = 0
        for sign in (1, -1):
            square = diag(gram)+(6 if match else 2)*sign*gram
            fourth = diag(quad)+6*quad+4*sign*(cube+cube.T)
            costs = 301150*square-(8 if match else 1)*fourth
            weights = W[:, None]*W
            if sign == -1:
                np.fill_diagonal(weights, 0)
            for x, w in zip(costs.flat, weights.flat, strict=True):
                if w:
                    assert x >= 0
                    out += int(w)*upper(min(24*32768, int(x)*32768//10**13))
        return (out+1)//2
    return total(False), total(True)


def convolution(a, d, count):
    cost = 0
    positions = np.arange(-48, 49, dtype=np.int64)
    rates = 301200000*positions**2+31000*positions**4+9*positions**6
    for block in range(30):
        hist = []
        for half in (0, 1):
            start = 128*half
            x = a[start:start+128, block, d]
            w = W[start:start+128]
            hist.append(sum(np.bincount(16+sign*x, weights=w, minlength=33)
                            for sign in (1, -1)).astype(np.int64))
        h = [hist[1]]*count+[hist[0]]*(3-count)
        dist = np.convolve(np.convolve(h[0], h[1]), h[2])
        cost += sum(int(m)*int(v) for m, v in zip(dist, rates, strict=True))//8
        single = hist[count % 2]
        m2 = int(single @ np.arange(-16, 17)**2)//2
        cost -= 301200000*(618 if count in (0, 3) else 208)*m2
    return cost


def check(executable):
    data = list(read())
    for _, _, pair, _ in data:
        for d, moments in enumerate(weighted_sites(pair)):
            x = pair[:, :, (np.arange(128)-d) % 128].astype(np.int64)
            for k, cached in zip((2, 4, 6), moments, strict=True):
                assert np.array_equal(x**k @ W[:128], cached)
    print("direct weighted rotations", len(data)*4*3)
    chosen = []
    for name in NAMES:
        chosen.append(max((v for v in data if v[0] == name),
                          key=lambda v: support.source.GAMMA[name][v[1]]))
    print("history pair shift old and new fourth norm ceilings at the same shift")
    for (name, r, pair, triple), result in zip(chosen, price_pairs(executable, chosen), strict=True):
        a = rows(pair)
        assert int(FACTOR*float((W*chi_theta(a)).sum())*(1-1e-9)) == support.source.GAMMA[name][r]
        assert direct(a) == result
        for d, moments in enumerate(weighted_sites(pair)):
            for count in range(4):
                assert convolution(a, d, count) == loss(moments, count)
        c = source.inputs(None, name)[0][(3*r+1) % 512]
        gamma = source.GAMMA[name][r]
        choices = shifted(c, gamma, *result, third_gain(pair), triple)
        bound, shift = min((source.root4(q), s) for s, (_, q) in choices)
        low = source.low_fourth([0]+c["par"])
        _, old = source.mixed([0]+c["low"], low, [0]+c["harm"], gamma, shift)
        assert bound < source.root4(old)
        print(name, r, shift, source.root4(old), bound)
    bad = bytearray(chosen[0][2].tobytes())
    bad[0] = 17
    for invalid in (bad, bad[:-1]):
        assert subprocess.run([executable], input=invalid, capture_output=True).returncode != 0
    print("rejected out-of-range and truncated input")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check(Path(sys.argv[1]).resolve())
