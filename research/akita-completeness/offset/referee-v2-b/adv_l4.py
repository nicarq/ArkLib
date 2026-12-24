#!/usr/bin/env python3
"""L4 on adversarial legal S_4 that F' cannot produce but Section 7.2/7.3 quantify over: every cell equal
to one spectrally concentrated vector, energy at or just below E*_4. Checks one-attempt admission
>= p_4, range failure <= eps(E*_4), the isotropy identity E||z_4||^2 = 31 E(S_4), and Lemma 5.3 with
f = E(S_5) response part. Usage: python adv_l4.py ATTEMPTS SEED"""
import sys
from pathlib import Path
import numpy as np
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sim import PK, WL, Filtered, fold, digits2, wnorm, D, CAP  # noqa: E402

E4STAR, P4, EPS4 = 24558997.5, 0.018644655, 0.000157056
n_att, seed = int(sys.argv[1]), int(sys.argv[2])
rng = np.random.default_rng(seed)
filt = Filtered(rng)
k = np.arange(D)
for label, freq in (("freq 0 (odd root 1)", 0), ("freq 21", 21)):
    x = np.cos(np.pi * (2 * freq + 1) * k / D)
    best = None
    for A in np.linspace(5, 25, 400):
        v = np.clip(np.rint((PK.T @ (A * x)) / WL), -16, 15)
        E = 1780 * float(np.sum((PK @ v) ** 2)) + 192 * 224
        if E <= E4STAR:
            best = (E, v)
    E, v = best
    S4 = np.zeros((2048, D)); S4[:1780] = v; S4[1780:1972] = -1
    phys = (S4 @ PK.T).reshape(8, 256, D)
    Ecell = float(np.sum(phys ** 2))
    caps = rng_ok = adm = 0
    ratio, f_adm, f_cap = [], 0.0, 0.0
    for _ in range(n_att):
        m = [filt() for _ in range(8)]
        z = np.rint(fold(phys, m)).astype(np.int64)
        nz = float(np.sum(z.astype(float) ** 2))
        y = z + rng.integers(-32, 32, size=z.shape)
        c_ok = nz <= CAP["L4"]
        r_ok = not np.any((y < -2080) | (y > 2015))
        l4, t4 = digits2(y, 64)
        f = wnorm(l4.astype(float)) + wnorm(t4.astype(float))
        ratio.append(nz / (31 * Ecell))
        caps += c_ok; rng_ok += r_ok; adm += c_ok and r_ok
        f_adm += f * (c_ok and r_ok); f_cap += f * c_ok
    p = adm / n_att
    print(f"{label}: E(S_4) = {Ecell:,.0f} (E*_4 = {E4STAR:,.0f}); {n_att} attempts: admitted {p:.4f} (proved >= {P4}); "
          f"range failures {n_att - rng_ok} (proved rate <= {EPS4}); mean ||z_4||^2/(31 E) = {np.mean(ratio):.4f} "
          f"(se {np.std(ratio) / np.sqrt(n_att):.4f}), sd {np.std(ratio):.4f}")
    if adm:
        lhs = f_adm / n_att / p
        rhs = (caps / n_att / p) * (f_cap / caps)
        print(f"   Lemma 5.3: E_1[f 1_adm]/p = {lhs:,.0f} <= (Pr[A']/p) E_1[f | A'] = {rhs:,.0f}: {lhs <= rhs + 1e-6}; Pr[A']/p = {caps / adm:.4f} (proved rbar_4 <= 1.3976)")
