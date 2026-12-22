import os
import sys
from fractions import Fraction as F
from hashlib import sha256
from math import ceil, isqrt
from pathlib import Path
from functools import cache

ROOT = Path(os.environ["SRC"])
FILES = Path.cwd()
PRICE = Path(sys.argv[1]).resolve()
saved_path = sys.path[:]
sys.path[:0] = [str(ROOT / "fourword" / "residual"), str(ROOT / "fourword")]
import envelope as env
from capture_check import spectral
from examples import image_prices, energies
from grid import S

sys.path[:] = saved_path
M = 10**6
cases = (6, 17, 56)
digests = (ROOT / "pooledcost" / "samples.log").read_text().splitlines()
assert len(digests) == 12
guide, rates, bands = env.c.prices(PRICE)


@cache
def state(n):
    shape = spectral(FILES / f"scatter{n}.s2")
    assert all(u <= env.REFINED_ENERGY and r <= env.REFINED_PEAK for u, r in shape)
    return shape


def capture(n, d):
    name, _, digest = digests[4 * cases.index(n) + d].split()
    p = FILES / f"scatter{n}-{d}.bin"
    assert name == f"scatter{n}" and sha256(p.read_bytes()).hexdigest() == digest
    e = energies(p, 6144)
    weights, avg = image_prices(e, rates, bands)
    sums = [
        sum(e[k] for k in range(j, 6144, 512) if 3312 <= k < 5712) for j in range(512)
    ]
    lo, mid = (
        [sum(e[k] for k in range(j, 3072, 512) if k % 3 == d) for j in range(512)]
        for d in range(2)
    )
    return weights, avg, sums, lo, mid


def score_lower(v, y, l, m, prices, params):
    u, _, _, a, b, t = params
    den = 4096
    h = max(0, 50 * v - 49 - y)
    rad = isqrt(l * den**2) + 16 * isqrt(m * den**2)
    q = max(0, env.root_upper(65536 * h) - rad)
    z = (
        max(126976 * h - 448 * 83776, F(3 * q * q, den**2)) - 3 * F(54408 * u, 1000)
    ) / 126976000
    t = F(t, 1000)
    x = max(-t, z)
    return max(
        0, F(prices[v] - 1, M) - a * (x**4 + 4 * t**3 * x + 3 * t**4) - b * (x + t) ** 2
    )


def comparison(n, d, tables, params):
    w, avg, s, l, m = capture(n, d)
    shape = state(n)
    total = budgets = lower = 0
    for j, (U, R) in enumerate(shape):
        g = range(j // 8 * 8, j // 8 * 8 + 8)
        k = sum(w[t] for t in g) // max(w[t] for t in g) if j < 240 else 1
        cap = (
            next(z for z in env.c.CAPS if max(avg[t] for t in g) <= z)
            if j < 240
            else 14336
        )
        q = tables[bands[j], cap, k][0]
        y = l[j] + m[j]
        rad = env.root_upper(l[j - 2]) + 16 * env.root_upper(m[j - 1])
        cost, v, budget = env.score(q, y, rad, params(U, R))
        lb = score_lower(v, y, l[j - 2], m[j - 1], q, params(U, R))
        lower += w[j] * lb
        total += w[j] * cost
        budgets += w[j] * budget
    V = sum(w)
    b = F(budgets, env.DEN * V)
    cap = M * (F(S, V) - F(3, 5))
    low = min(cap, F(lower, V)) + b
    high = min(cap, F(total, env.DEN * V) - b) + b
    assert 1480 < low <= high
    return low // 1, ceil(high), ceil(b)


def main():
    tables, *_ = env.grids()
    for n in cases:
        for d in range(4):
            orig = comparison(n, d, tables, lambda u, r: env.REFINED)
            tight = comparison(n, d, tables, lambda u, r: (u, *env.REFINED[1:]))
            print(n, d, "signed original and with exact U", *orig, *tight, flush=True)


if __name__ == "__main__":
    main()
