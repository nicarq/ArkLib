#!/usr/bin/env python3
"""Sampled sanity check of Lemma 5.4's H-plane quantities (not a proof step).

Builds S_3 with the layout of premise L (hr.md Section 2), packs every cell with the mirror of
pack_tensor_base_lift_i8_digits (range/gen_inputs.py), folds it with 12 random weight-31 masks
(uniform supports, fair signs; the colex law is not reproduced) and reports ||z_3||_w^2 and its
xi part Xi. Usage: python3 -I sim_h.py [samples] [seed] > sim_h.log
"""
import random
import sys
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "range"))
from gen_inputs import pack  # noqa: E402

D = 128
WL = [1 if j % 4 == 0 else 2 for j in range(D)]
EZ2 = 105744.44


def mask(rng):
    return [(j, rng.choice((1, -1))) for j in rng.sample(range(D), 31)]


def mul_add(acc, c, p):
    for j, sgn in c:
        sh = [-v for v in p[D - j:]] + p[:D - j] if j else p
        if sgn > 0:
            acc[:] = [a + v for a, v in zip(acc, sh)]
        else:
            acc[:] = [a - v for a, v in zip(acc, sh)]


def sample(rng):
    sd = EZ2 ** 0.5
    elems = []
    for _ in range(1024):
        low0, low1, top = [], [], []
        for _ in range(D):
            y = round(rng.gauss(0, sd)) + rng.randint(-136, 119)
            r = ((y + 136) % 256) - 136
            d0 = ((r + 8) % 16) - 8
            d1 = (r - d0) // 16
            low0.append(d0)
            low1.append(d1)
            top.append((y - r) // 256)
        elems.append((low0, low1, top))
    masks = [mask(rng) for _ in range(12)]
    tot = xi = 0.0
    for e in range(512):
        z = [0] * D
        zx = [0] * D
        for r in range(12):
            if r < 6:
                n = 512 * r + e
                cell = elems[n // 3][n % 3]
                centered = n % 3 != 2
            elif r < 11 or e < 80:
                cell = [rng.randint(-8, 7) for _ in range(D)]
                centered = True
            elif e < 272:
                cell = [rng.choice((-1, 0)) for _ in range(D)]
                centered = False
            else:
                continue
            p = pack(cell)
            mul_add(z, masks[r], p)
            if centered:
                mul_add(zx, masks[r], pack([v + 0.5 for v in cell]))
        tot += sum(w * v * v for w, v in zip(WL, z))
        xi += sum(w * v * v for w, v in zip(WL, zx))
    return tot, xi


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    D_EXACT = 31 * 392 * 21.25 * 4688
    rows = [sample(rng) for _ in range(n)]
    for t, x in rows:
        print(f"||z_3||_w^2 = {t:,.0f}   Xi = {x:,.0f}   Xi - D = {x - D_EXACT:+,.0f}")
    mt = sum(t for t, _ in rows) / n
    mx = sum(x for _, x in rows) / n
    sx = (sum((x - mx) ** 2 for _, x in rows) / (n - 1)) ** 0.5
    st = (sum((t - mt) ** 2 for t, _ in rows) / (n - 1)) ** 0.5
    print(f"samples {n}: mean ||z_3||_w^2 {mt:,.0f} (sd {st:,.0f}); mean Xi {mx:,.0f} (sd {sx:,.0f}); D = {D_EXACT:,.0f}")
    print("proved: E Xi = D; E||z_3||_w^2 <= D + E Q = 1,250,462,226; sd(X) <= 3.2944e7 (v2.log)")


if __name__ == "__main__":
    main()
