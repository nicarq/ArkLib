from fractions import Fraction as F
from math import ceil
from sharp_base import curves
from sparse_profile import tailcap, norm_up


def label(r, j, mod):
    p = 171 * (j - 2) % 512
    return (((p + 64) // 128) % 4 == r % 4, p // 32 % mod == r)


def shape(r, j, cap, mod):
    u = v = 0
    for z in range(171 * (j - 2) % 512, 30720, 512):
        a, b = 14336, 103000
        if z < 12288:
            if z // 16 % 3 == 2:
                a, b = 224 * cap**2, 8 * 224 * cap**2
        elif z < 15808:
            h = (z - 12288) // 32
            if h % mod != r and h != 109:
                a, b = 0, 0
        elif z < 29696:
            h = (z - 15808) // 128
            if h % mod == r:
                a, b = 8200, 38000
            else:
                a, b = 0, 0
        else:
            a, b = tailcap(z - 29696)
        u += a
        v += b
    return u, v


def profiles(mod, cap):
    bykey = {}
    for r in range(mod):
        for j in range(512):
            old = bykey.get(label(r, j, mod), (0, 0))
            bykey[label(r, j, mod)] = tuple(map(max, old, shape(r, j, cap, mod)))
    out = {}
    for k, (u, v) in bykey.items():
        h = 296 + ceil(F(1286 * u, 10**6))
        m, s = norm_up(v)
        print(k, u, v, h, s, m)
        out[k] = curves.centered(h, 28672, s, m)
    return out
