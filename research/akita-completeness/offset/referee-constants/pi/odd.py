#!/usr/bin/env python3
"""Odd-position L5 bound (hr.md Lemma 4.2) from the independently computed K(h) of pi5shell.log.

B(E) = min(1, min_h 128 (25/12)^7 K(h) exp((31/128) kappa(h) E)), kappa(h) = (cosh 64h - 1)/4096,
phi(Z) = (sqrt(2Z)/64 + sqrt(896))^2, G = B o phi nondecreasing. Bound on sup sum_{p<64} G(Z_p) over sum Z_p <= cap:
positions with Z_p <= z1 give at most 64 G(z1); a position with Z_p in [g_i, g_{i+1}] gives G(g_{i+1}) <= Z_p G(g_{i+1})/g_i.
Floats (a check, not a proof). Also compares K(h) with the original hr/l5.log.
"""
import math
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
mine = [(float(h), float(k)) for h, k in re.findall(r"^K (\S+) (\S+)$", (HERE / "pi5shell.log").read_text(), re.M)]
orig = [(float.fromhex(h), float.fromhex(k)) for h, k in re.findall(r"^K (\S+) (\S+)$", (HERE.parent.parent / "hr" / "l5.log").read_text(), re.M)]
assert len(mine) == len(orig)
rel = max(abs(o[1] / m[1] - 1) for m, o in zip(mine, orig))
low = min(o[1] / m[1] for m, o in zip(mine, orig))
print(f"K(h): {len(mine)} grid points; max relative difference original vs mine {rel:.2e}; smallest ratio original/mine {low:.12f}")
DENS7 = (25 / 12) ** 7


def B(E):
    best = 1.0
    for h, k in mine:
        kap = (math.cosh(64 * h) - 1) / 4096
        best = min(best, 128 * DENS7 * k * math.exp(31 / 128 * kap * E))
    return best


def phi(Z):
    return (math.sqrt(2 * Z) / 64 + math.sqrt(896)) ** 2


def odd_bound(cap, n):
    z1 = cap / 10**5
    grid = sorted({z1 * (cap / z1) ** (i / n) for i in range(n + 1)})
    G = [B(phi(z)) for z in grid]
    return 64 * G[0] + cap * max(G[i + 1] / grid[i] for i in range(len(grid) - 1)), G[-1]


for cap in (776026197, 791546721):
    for n in (160, 640):
        o, gc = odd_bound(cap, n)
        print(f"cap {cap:,}, grid {n}: odd bound {o:.9f}; one position holding the whole cap {gc:.6e}")
