#!/usr/bin/env python3
"""Independent Monte Carlo of the edited (F') prover, stages L2 to T, at the real shapes.

Written from premise L (hr.md Section 2, checked on dumps by layout_recover.py), the windows of
soundness-fprime.md Section 0 and completeness.md 2.1. Not a proof step: sampled values only.

Model (every simplification is listed in referee-v2-b.md, Section 2):
- S_2: 30 rows x 1024 positions of logical cells (a dump's l3908608.i8, or a synthetic legal input).
- L2, L3 masks: colex law of the first 2^98 ranks, fair independent signs (completeness.md 2.3).
- L4, L5, T masks: uniform 31-subset with fair signs, accepted iff max_k |c_hat(k)| <= 13 on the
  odd 256th roots (refs/op_norm.rs predicate, in double precision); the pool never fails.
- Fold: z[p] = sum_r c_r * Pack(S[r*P + p]) in Z[X]/(X^128+1); Pack = pack_tensor_base_lift_i8_digits.
- Response offsets u^(h) uniform on [-136,119] (h=2), [-16,15] (h=3), [-32,31] (h=4,5), fresh per attempt.
- Field cells: x uniform on budget.field_range(b, depth), balanced digits, ring f digit d at cell f*depth+d.
- Binary cells: i.i.d. uniform digits in {-1, 0} (stands in for negative-binary digits of uniform images).
- Tests: L2 [-2184,1911], L3 [-528,495], L4/L5 [-2080,2015] on y = z + u; caps on ||z||^2 at L4, L5, T;
  T also checks |z| < 2^15 and the Rice payload sum(9 + floor(2|v|/256)) <= 196,608 bits.
- Energies are extended (top digit unbounded), as in completeness.md Lemma 6.4.

Usage: python sim.py INPUT CHAINS SEED [L4_EXTRA L5_EXTRA T_EXTRA] > out.json
INPUT is dump:<dir> or syn:<name>.
"""
import json
import os
import random
import sys
from math import comb
from pathlib import Path

import numpy as np

D = 128
Q = 2**32 - 99
HALFQ = (Q - 1) // 2
CAP = {"L4": 776026197, "L5": 1603011704, "T": 1135350370}
WL = np.array([1 if j % 4 == 0 else 2 for j in range(D)], dtype=float)
TW = np.exp(1j * np.pi * np.arange(D) / D)
CT = [[comb(a, k) for k in range(32)] for a in range(D)]


def pack_matrix():
    K, half = 4, 16
    M = np.zeros((D, D))
    for idx in range(D // K):
        for j in range(K):
            col = K * idx + j
            if idx < half:
                s = idx
                if j == 0:
                    M[s, col] += 1
                else:
                    M[s + j * half, col] += 1
                    M[s + D - j * half, col] -= 1
            else:
                s = idx - half + D // 2
                if j == 0:
                    M[s, col] += 1
                else:
                    M[s + j * half, col] += 1
                    M[s - j * half, col] += 1
    return M


PK = pack_matrix()
assert np.allclose(PK.T @ PK, np.diag(WL))


def negmat(c):
    M = np.zeros((D, D))
    k = np.arange(D)
    for j in np.nonzero(c)[0]:
        M[k, (k - j) % D] += c[j] * np.where(k >= j, 1.0, -1.0)
    return M


def colex_mask(pyrng):
    r = pyrng.getrandbits(98)
    c = np.zeros(D)
    top = D
    for k in range(31, 0, -1):
        lo, hi = k - 1, top - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if CT[mid][k] <= r:
                lo = mid
            else:
                hi = mid - 1
        r -= CT[lo][k]
        c[lo] = 1.0 if pyrng.getrandbits(1) else -1.0
        top = lo
    assert r == 0 and np.count_nonzero(c) == 31
    return c


class Filtered:
    def __init__(self, rng):
        self.rng, self.buf, self.drawn, self.acc = rng, [], 0, 0

    def __call__(self):
        while not self.buf:
            n = 256
            sup = np.argsort(self.rng.random((n, D)), axis=1)[:, :31]
            c = np.zeros((n, D))
            np.put_along_axis(c, sup, self.rng.choice((-1.0, 1.0), size=(n, 31)), axis=1)
            g = np.max(np.abs(np.fft.ifft(c * TW, axis=1) * D), axis=1)
            ok = c[g <= 13.0]
            self.drawn += n
            self.acc += len(ok)
            self.buf = list(ok)
        return self.buf.pop()


def fold(phys, masks):
    """phys: rows x P x 128 physical cells; returns z (P x 128) as float (exact integers)."""
    rows = phys.shape[0]
    big = np.concatenate([negmat(masks[r]).T for r in range(rows)], axis=0)  # (rows*128) x 128
    return phys.transpose(1, 0, 2).reshape(phys.shape[1], rows * D) @ big


def field_range(b, depth):
    reach = (b // 2 - 1) * (b**depth - 1) // (b - 1)
    lo, hi = -HALFQ, HALFQ
    if hi > reach:
        hi, lo = reach, reach - Q + 1
    return lo, hi


def field_cells(rng, nrings, b, depth):
    lo, hi = field_range(b, depth)
    x = rng.integers(lo, hi + 1, size=(nrings, D), dtype=np.int64)
    h = b // 2
    out = np.empty((nrings, depth, D), dtype=np.int64)
    for d in range(depth - 1):
        dig = ((x + h) % b) - h
        out[:, d] = dig
        x = (x - dig) // b
    out[:, depth - 1] = x
    return out.reshape(nrings * depth, D)


def digits2(y, b):
    h = b // 2
    low = ((y + h) % b) - h
    return low, (y - low) // b


def energy(cells):
    return float(np.sum((cells.reshape(-1, D) @ PK.T) ** 2))


def wnorm(z):
    return float(np.sum(WL * z * z))


def synthetic(name, rng):
    n = 30 * 1024
    if name == "ext_m8":
        return np.full((n, D), -8)
    if name == "ext_p7":
        return np.full((n, D), 7)
    if name == "alt":
        return np.tile(np.where(np.arange(D) % 2 == 0, -8, 7), (n, 1))
    if name == "mult_half":
        return rng.choice((-8, 0), size=(n, D))
    if name == "uniform":
        return rng.integers(-8, 8, size=(n, D))
    if name == "equal_rand":
        return np.tile(rng.integers(-8, 8, size=D), (n, 1))
    if name == "zero":
        return np.zeros((n, D), dtype=np.int64)
    if name == "sparse":
        s = np.zeros((n, D), dtype=np.int64)
        s[0] = -8
        return s
    raise SystemExit(f"unknown synthetic input {name}")


def load_s2(spec, rng):
    kind, arg = spec.split(":", 1)
    if kind == "dump":
        raw = np.frombuffer(Path(arg, "l3908608.i8").read_bytes(), dtype=np.int8).astype(np.int64).reshape(-1, D)
        s = np.zeros((30 * 1024, D), dtype=np.int64)
        s[:len(raw)] = raw
        return s
    return synthetic(arg, rng)


def chain(rng, pyrng, filt, phys2, nx4, nx5, nxT):
    out = {}
    # ---- L2
    m2 = [colex_mask(pyrng) for _ in range(30)]
    z2 = np.rint(fold(phys2, m2)).astype(np.int64)  # 1024 x 128
    y2 = z2 + rng.integers(-136, 120, size=z2.shape)
    out["L2_fail"] = bool(np.any((y2 < -2184) | (y2 > 1911)))
    out["Ez2sq_max_coord"] = float(np.max(np.mean(z2.astype(float) ** 2, axis=0)))
    out["z2sq_mean"] = float(np.mean(z2.astype(float) ** 2))
    l = ((y2 + 136) % 256) - 136
    d0 = ((l + 8) % 16) - 8
    d1 = (l - d0) // 16
    t2 = (y2 - l) // 256
    # ---- S_3 (12 x 512): response 3072, field 330x8 base 16, binary 192, zero 240
    S3 = np.zeros((6144, D), dtype=np.int64)
    S3[0:3072:3], S3[1:3072:3], S3[2:3072:3] = d0, d1, t2
    S3[3072:5712] = field_cells(rng, 330, 16, 8)
    S3[5712:5904] = rng.integers(-1, 1, size=(192, D))
    out["E_S3"] = energy(S3)
    xi = np.zeros((6144, D))
    bb = np.zeros((6144, D))
    xi_rows = np.zeros(6144, dtype=bool)
    xi_rows[0:3072:3] = xi_rows[1:3072:3] = True
    xi_rows[3072:5712] = True
    xi[xi_rows] = S3[xi_rows] + 0.5
    bb[xi_rows] = -0.5
    bb[~xi_rows] = S3[~xi_rows]
    m3 = [colex_mask(pyrng) for _ in range(12)]
    zx = fold((xi @ PK.T).reshape(12, 512, D), m3)
    zb = fold((bb @ PK.T).reshape(12, 512, D), m3)
    z3 = np.rint(zx + zb).astype(np.int64)
    out["Xi"], out["Q"], out["cross"] = wnorm(zx), wnorm(zb), 2 * float(np.sum(WL * zx * zb))
    out["z3w"] = wnorm(z3.astype(float))
    y3 = z3 + rng.integers(-16, 16, size=z3.shape)
    out["L3_fail"] = bool(np.any((y3 < -528) | (y3 > 495)))
    out["L3_fail_coords"] = int(np.count_nonzero((y3 < -528) | (y3 > 495)))
    l3, t3 = digits2(y3, 32)
    # ---- S_4 (8 x 256): response 1024, field 108x7 base 32, binary 192, zero 76
    S4 = np.zeros((2048, D), dtype=np.int64)
    S4[0:1024:2], S4[1:1024:2] = l3, t3
    S4[1024:1780] = field_cells(rng, 108, 32, 7)
    S4[1780:1972] = rng.integers(-1, 1, size=(192, D))
    out["U"] = wnorm(l3.astype(float))
    out["H"] = wnorm(t3.astype(float))
    out["Phi4"] = energy(S4[1024:1780])
    out["Bin4"] = energy(S4[1780:1972])
    out["E_S4"] = out["U"] + out["H"] + out["Phi4"] + out["Bin4"]
    out["S4_legal"] = not out["L3_fail"]
    phys4 = (S4 @ PK.T).reshape(8, 256, D).astype(float)
    # field cells of S_5 are drawn before the L4 attempts (Lemma 5.2)
    F5 = field_cells(rng, 64, 64, 6)
    E_F5 = energy(F5)
    att4, sel4, n4 = [], None, 0
    while n4 < 4096 and (sel4 is None or n4 < nx4):
        m4 = [filt() for _ in range(8)]
        z4 = np.rint(fold(phys4, m4)).astype(np.int64)
        y4 = z4 + rng.integers(-32, 32, size=z4.shape)
        nz = float(np.sum(z4.astype(float) ** 2))
        cap_ok = nz <= CAP["L4"]
        rng_ok = not np.any((y4 < -2080) | (y4 > 2015))
        l4, t4 = digits2(y4, 64)
        e5 = wnorm(l4.astype(float)) + wnorm(t4.astype(float)) + E_F5
        att4.append((nz, cap_ok, rng_ok, e5))
        if sel4 is None and cap_ok and rng_ok:
            sel4 = (l4, t4, e5)
        n4 += 1
    out["L4_att"] = att4
    out["L4_used"] = next((i + 1 for i, a in enumerate(att4) if a[1] and a[2]), None)
    if sel4 is None:
        out["L4_exhausted"] = True
        return out
    l4, t4, out["E_S5"] = sel4
    S5 = np.zeros((896, D), dtype=np.int64)
    S5[0:512:2], S5[1:512:2] = l4, t4
    S5[512:896] = F5
    phys5 = (S5 @ PK.T).reshape(7, 128, D).astype(float)
    FT = field_cells(rng, 63, 64, 6)
    E_FT = energy(FT)
    att5, sel5, n5 = [], None, 0
    while n5 < 4096 and (sel5 is None or n5 < nx5):
        m5 = [filt() for _ in range(7)]
        z5 = np.rint(fold(phys5, m5)).astype(np.int64)
        y5 = z5 + rng.integers(-32, 32, size=z5.shape)
        nz = float(np.sum(z5.astype(float) ** 2))
        bad = (y5 < -2080) | (y5 > 2015)
        cap_ok = nz <= CAP["L5"]
        ev = bool(np.any(bad[0::2]))
        od = bool(np.any(bad[1::2]))
        l5, t5 = digits2(y5, 64)
        eT = wnorm(l5.astype(float)) + wnorm(t5.astype(float)) + E_FT
        att5.append((nz, cap_ok, ev, od, eT))
        if sel5 is None and cap_ok and not (ev or od):
            sel5 = (l5, t5, eT)
        n5 += 1
    out["L5_att"] = att5
    if sel5 is None:
        out["L5_exhausted"] = True
        return out
    l5, t5, out["E_ST"] = sel5
    ST = np.zeros((640, D), dtype=np.int64)
    ST[0:256:2], ST[1:256:2] = l5, t5
    ST[256:634] = FT
    physT = (ST @ PK.T).reshape(5, 128, D).astype(float)
    attT, nT, okT = [], 0, False
    while nT < 4096 and (not okT or nT < nxT):
        mT = [filt() for _ in range(5)]
        zT = np.rint(fold(physT, mT)).astype(np.int64)
        nz = float(np.sum(zT.astype(float) ** 2))
        fit = bool(np.max(np.abs(zT)) < 2**15)
        pay = int(np.sum(9 + (2 * np.abs(zT)) // 256))
        acc = nz <= CAP["T"] and fit and pay <= 196608
        attT.append((nz, acc, pay))
        okT = okT or acc
        nT += 1
    out["T_att"] = attT
    out["T_exhausted"] = not okT
    return out


def main():
    spec, chains, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    nx4, nx5, nxT = (int(x) for x in sys.argv[4:7]) if len(sys.argv) > 6 else (8, 8, 4)
    rng = np.random.default_rng(seed)
    pyrng = random.Random(seed)
    filt = Filtered(rng)
    S2 = load_s2(spec, rng)
    assert S2.min() >= -8 and S2.max() <= 7
    phys2 = (S2 @ PK.T).reshape(30, 1024, D).astype(float)
    res = [chain(rng, pyrng, filt, phys2, nx4, nx5, nxT) for _ in range(chains)]
    json.dump({"input": spec, "seed": seed, "chains": res, "filter_rate": filt.acc / max(filt.drawn, 1),
               "E_S2": float(np.sum(phys2**2))}, sys.stdout)


if __name__ == "__main__":
    os.environ.setdefault("VECLIB_MAXIMUM_THREADS", "1")
    main()
