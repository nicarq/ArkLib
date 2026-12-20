"""Certified lower bound gamma on -E A for the first middle harmonic A of every pair.

    python -B harmonic_mean.py STAGED > gamma.tsv      (STAGED holds roots3/, fix/, stage13/)

Written argument. On the parity-p grid h(z) = 2 Re(g_p e^{i theta z}), theta = pi/128,
g_p = (1/128) sum_{w = p mod 2} g(w) e^{-i theta w}, g = y^2 - 43/2 (directl3/argument.md).
Since 1_{z even} = (1 + (-1)^z)/2, for every integer z
    h(z) = Re((g_0 + g_1) e^{i theta z}) + Re((g_0 - g_1) e^{i (theta + pi) z}).
The response z_i = sum_b sum_{s in S_b} eps_bs a_ibs has independent blocks and fair signs, so
chi_i(t) = E e^{i t z_i} = prod_b E_{S_b} prod_{s in S_b} cos(t a_ibs) is real, and
    E h(z_i) = alpha chi_i(theta) + alpha' chi_i(theta + pi),
alpha = Re(g_0 + g_1), alpha' = Re(g_0 - g_1). All |a| <= 16, so cos(theta a) > 0, and
|cos((theta + pi) a)| = cos(theta a) for integer a, hence |chi_i(theta + pi)| <= chi_i(theta).
With alpha + |alpha'| < 0 (asserted below) and A = sum_i w_i h(z_i),
    -E A >= (-alpha - |alpha'|) sum_i w_i chi_i(theta) >= gamma >= 0.

Computational certificate. chi_i(theta) is evaluated by colex.block on cosines rounded down
(two ulps below the library value). Every operation adds or multiplies positive numbers; one
block takes fewer than 2*128 + 2*31 + 40 rounded operations and a row has 30 blocks, so the
computed value is at least the true one times (1 - 2^-53)^12000 > 1 - 2e-12. gamma is the floor
after a relative margin 1e-9 and an absolute margin 1e-6 on alpha, alpha'.
"""
import sys
from pathlib import Path

import numpy as np

from colex import block

n = 128
K = np.arange(n)
IDX = (K[:, None]-K[None, :]) % n
SIGN = np.where(K[:, None] < K[None, :], -1, 1)
W = np.tile(np.where(np.arange(n) % 4 == 0, 1, 2), 2)


def middle_square(z):
    x = ((z+8) % 16)-8
    c = (z-x)//16
    y = ((c+8) % 16)-8
    return y*y


def coefficients():
    w = np.arange(256)
    g = middle_square(w)-21.5
    gp = [(g[w % 2 == p]*np.exp(-1j*np.pi*w[w % 2 == p]/128)).sum()/128 for p in (0, 1)]
    return (gp[0]+gp[1]).real, (gp[0]-gp[1]).real


ALPHA, ALPHA2 = coefficients()
FACTOR = -ALPHA-abs(ALPHA2)-1e-6
assert FACTOR > 26
COS = np.nextafter(np.nextafter(np.cos(np.pi*np.arange(-16, 17)/128), 0), 0)


def pair_rows(src, r):
    """Signed rotation rows of pair r: (256 rows, 30 blocks, 128 sites), entries in [-16, 16]."""
    cells = src[:, [r, r+512], :].astype(np.int64)
    a = cells[:, :, IDX]*SIGN
    return a.transpose(1, 2, 0, 3).reshape(256, 30, n)


def chi_theta(rows):
    x = COS[rows+16]
    active = np.any(rows != 0, axis=2)
    out = np.ones(rows.shape[:2])
    if active.any():
        out[active] = block(x[active])
    return out.prod(axis=1)


def gamma(src, r):
    s = float((W*chi_theta(pair_rows(src, r))).sum())
    return max(0, int(np.floor(FACTOR*s*(1-1e-9))))


if __name__ == "__main__":
    staged = Path(sys.argv[1])
    here = Path(__file__).resolve().parent
    print("history\tgamma_by_pair")
    for line in (here/"histories.txt").read_text().splitlines():
        d, name = line.split()
        src = np.fromfile(staged/d/(name+".source"), dtype=np.int8).reshape(30, 1024, n)
        assert abs(src.astype(int)).max() <= 16
        print(name+"\t"+" ".join(str(gamma(src, r)) for r in range(512)), flush=True)
