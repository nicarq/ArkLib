"""Integer upper moments on one pair under shared colex supports and signs."""
from fractions import Fraction as F
from math import ceil, comb

import numpy as np

from records import FAMILIES, support

source = support.source


def site_count(site):
    return sum(comb(n-1, k-1) if site < n else comb(n, k) if site in top else 0
               for top, n, k in FAMILIES)


MASSES = tuple(ceil(F(10**6*sum(site_count(s) for s in range(d, 128, 4)), 2**98))
               for d in range(4))


def exp_lower(x):
    scale = 1 << 56
    y = max(0, scale-ceil(x*(scale >> 16)))
    for _ in range(16):
        y = y*y//scale
    return F(y, scale)


def weighted_sites(pair):
    squared = pair.astype(np.int64)**2
    for residue in range(4):
        yield tuple(2*p.sum(axis=2)-p[:, :, (-residue) % 4::4].sum(axis=2)
                    for p in (squared, squared**2, squared**3))


def loss(moments, right):
    left = 3-right
    (x, y), (i, j), (h, l) = (q.T for q in moments)
    m2 = int((left*x+right*y).sum())*224**2
    pairs = comb(left, 2)*x*x + comb(right, 2)*y*y + left*right*x*y
    m4 = int((left*i+right*j).sum())*224**2 + 6*224*int(pairs.sum())
    mixed = left*(left-1)*x*i+right*(right-1)*y*j+left*right*(i*y+j*x)
    m6 = (int((left*h+right*l).sum())*224**2 + 15*224*int(mixed.sum())
          + 90*int((x**left*y**right).sum()))
    singleton = x if right % 2 == 0 else y
    m2 -= (618 if right in (0, 3) else 208)*int(singleton.sum())
    assert min(m2, m4, m6) >= 0
    return 301200000*m2+31000*m4+9*m6


def third_gain(pair):
    total = F(0)
    sites = list(weighted_sites(pair))
    for right in range(4):
        mass = 224**3-(3 if right in (0, 3) else 1)*208*224
        weighted = sum(p*loss(v, right) for p, v in zip(MASSES, sites, strict=True))
        total += comb(3, right)*mass*exp_lower(F(weighted, mass*10**18))
    return int(17730*total)


def shifted(c, gamma, linear, matching, gain, triple):
    row = [0]+c["harm"]
    old_v, old_q = source.harmonic(row)
    v, q = source.harmonic([0, linear, matching, 0])
    v, q = min(v, old_v), min(q, old_q)
    vx = c["low"][2]
    qx = source.low_fourth([0]+c["par"])
    cubic_x = 7104*1600 + (triple+27*448-1)//(27*448)
    for s in sorted({gamma*f//8 for f in range(9)}):
        vb = v+s*s-2*s*gamma
        qb = q+s**4-4*s**3*gamma+6*s*s*v-4*s*(844000*gamma+gain)
        assert min(vb, qb) >= 0
        cross, err, tail = source.errors(row, s)
        second = min((source.up_sqrt(vx)+source.up_sqrt(vb))**2, vx+vb+2*cross)
        both = min(420*832*vb+err, source.up_sqrt(qx*qb))
        left = min(triple+s*cubic_x, source.up_sqrt(qx*both))
        right = min(tail, source.up_sqrt(qb*both))
        yield s, (second, qx+qb+6*both+4*left+4*right)
