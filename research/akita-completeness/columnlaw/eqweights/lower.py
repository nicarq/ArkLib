"""Numerical experiment at full size: how large the true word multiplier is (eqweights.md, section 8).

q = 2^32 - 99, K = F_q[X]/(X^4 - 2) (any model of F_{q^4} will do), tau = constant coefficient.
For random points rho in K^12, random a in K and random full words (eleven consecutive values of h,
one value of i) the script forms the true phases t_l = tau(a beta_{h0+l, i}(rho)) and evaluates the
exact multiplier |Phi(a, k)| at a few good k.  This is a LOWER bound for max_k |Phi|.  It also
checks the upper bound of Lemma 1 on every evaluation, checks the block formula against a direct
sum over all q words once, and checks the aligned point r_t = 8^(2^t).
"""
import sys
import numpy as np

q = 2**32 - 99
NONRESIDUE = 2
# X^4 - c is irreducible over F_q when c and -4c are non-squares (Lidl-Niederreiter, Theorem 3.75)
assert pow(NONRESIDUE, (q - 1) // 2, q) == q - 1 and pow(-4 * NONRESIDUE % q, (q - 1) // 2, q) == q - 1


def kmul(x, y):
    z = [0] * 7
    for i in range(4):
        for j in range(4):
            z[i + j] += x[i] * y[j]
    return tuple((z[i] + NONRESIDUE * z[i + 4]) % q if i < 3 else z[i] % q for i in range(4))


def kadd(x, y):
    return tuple((a + b) % q for a, b in zip(x, y))


def kneg(x):
    return tuple((-a) % q for a in x)


ONE = (1, 0, 0, 0)


def eq_weights(coords):
    w = [ONE]
    for c in coords:
        hi = [kmul(v, c) for v in w]
        w = [kadd(v, kneg(h)) for v, h in zip(w, hi)] + hi
    return w                                           # bit t of the index belongs to coords[t]


def blocks():
    lo, hi = -(q - 1) // 2, (q - 1) // 2
    out = []

    def visit(level, top, digs):
        a, b = top - 4 * (8**level - 1) // 7, top + 3 * (8**level - 1) // 7
        if b < lo or a > hi:
            return
        if lo <= a and b <= hi:
            out.append((level, list(digs)))
            return
        for d in range(-4, 4):
            visit(level - 1, top + d * 8 ** (level - 1), [d] + digs)

    visit(11, 0, [])
    return out


BLOCKS = blocks()
DIG = np.arange(-4, 4)


def exact_phi(t, ks):
    """|Phi(t, k)| for each k in ks, by the block decomposition of the centred range (exact up to rounding)."""
    res = []
    for k in ks:
        phi = np.array([((k * 8**l + t[l]) % q) / q for l in range(11)])
        S = np.exp(2j * np.pi * np.outer(phi, DIG)).sum(axis=1)       # S[l] = sum_d e(d phi_l)
        low = np.concatenate([[1.0 + 0j], np.cumprod(S)])             # low[L] = prod_{l<L} S[l]
        total = 0j
        for L, digs in BLOCKS:
            total += np.exp(2j * np.pi * float(np.dot(digs, phi[L:]))) * low[L]
        res.append(abs(total) / q)
    return np.array(res)


def direct_phi(t, k):
    total = 0j
    step = 1 << 24
    for start in range(-(q - 1) // 2, (q - 1) // 2 + 1, step):
        u = np.arange(start, min(start + step, (q - 1) // 2 + 1), dtype=np.int64)
        phase = (u % q).astype(np.float64) * (k / q)
        phase -= np.floor(phase)
        v = u.copy()
        for l in range(11):
            d = ((v + 4) & 7) - 4
            phase += d * (t[l] / q)
            v = (v - d) >> 3
        assert not v.any()
        total += np.exp(2j * np.pi * phase).sum()
    return abs(total) / q


def D8(x):
    s = np.sin(np.pi * x)
    with np.errstate(divide="ignore", invalid="ignore"):
        r = np.abs(np.sin(8 * np.pi * x) / (8 * s))
    return np.where(np.abs(s) < 1e-13, 1.0, r)


M = 1 << 12
PSI = np.arange(M) / M
DPSI = D8(PSI)


def candidates(t, keep=6):
    """Good k from the model with free real phase: dynamic programme over levels 0..9, then round."""
    sig = [((t[l + 1] - 8 * t[l]) % q) / q for l in range(9)]
    f, back = DPSI.copy(), []
    for s in sig:
        x = ((PSI[None, :] - s + np.arange(8)[:, None]) / 8 % 1.0) * M
        i = np.floor(x).astype(int)
        vals = f[i % M] * (1 - (x - i)) + f[(i + 1) % M] * (x - i)
        back.append(vals.argmax(axis=0))
        f = DPSI * vals.max(axis=0)
    ks = set()
    for j in np.argsort(f)[-keep:]:
        psi = PSI[j]
        idx = j
        for l in range(8, -1, -1):
            m = back[l][int(round(psi * M)) % M]
            psi = ((psi - sig[l] + m) / 8) % 1.0
        k0 = (round(psi * q) - t[0]) % q
        ks.update((k0 + e) % q for e in range(-3, 4))
    return sorted(ks)


def G(s):
    return 1 - (7 / 54) * np.sin(np.pi * s) ** 2


def upper(t, p_L):
    g = G(np.array([((t[l + 1] - 8 * t[l]) % q) / q for l in range(9)]))
    return sum(w * np.prod(g[: min(max(L - 1, 0), 9)]) for L, w in enumerate(p_L))


def main():
    counts = np.bincount([L for L, _ in BLOCKS], minlength=12)
    p_L = [int(c) * 8**L / q for L, c in enumerate(counts)]
    rng = np.random.default_rng(2026)
    rnd = lambda: tuple(int(x) for x in rng.integers(0, q, size=4))
    print(f"{len(BLOCKS)} blocks; counts by level {counts.tolist()}")

    t = [int(x) for x in rng.integers(0, q, size=11)]
    ks = candidates(t)
    k = ks[int(exact_phi(t, ks).argmax())]
    a, b = exact_phi(t, [k])[0], direct_phi(t, k)
    print(f"block formula against the direct sum over all q words, one (t, k): {a:.9f} and {b:.9f} "
          f"(the direct sum carries rounding error near 1e-7 per term)")
    assert abs(a - b) < 1e-6

    logs, ups, worst = [], [], 0.0
    for trial in range(4):
        rho = [rnd() for _ in range(12)]
        wh, wi = eq_weights(rho[:8]), eq_weights(rho[8:])
        per = []
        for _ in range(250):
            aa, h0, i = rnd(), int(rng.integers(0, 246)), int(rng.integers(0, 16))
            t = [kmul(aa, kmul(wh[h0 + l], wi[i]))[0] for l in range(11)]
            f = exact_phi(t, candidates(t)).max()
            u = upper(t, p_L)
            assert f <= u + 1e-9
            worst = max(worst, f / u)
            per.append(np.log2(f)); ups.append(np.log2(u))
        logs.append(per)
        print(f"point {trial}: 250 (a, word) samples, mean log2 of the multiplier found = {np.mean(per):.4f}", flush=True)
    logs = np.array(logs)
    b = -logs.mean()
    se = logs.std() / np.sqrt(logs.size)
    print(f"all {logs.size} samples: mean log2 F >= {-b:.4f} (standard error {se:.4f}); mean log2 of the Lemma 1 bound = {np.mean(ups):.4f}; "
          f"largest found/bound = {worst:.4f}")
    print(f"point.md section 5.3 assumed -0.42 per digit variable, that is {-0.42*11:.2f} per word")
    for images in (6, 8, 11, 12, 16, 20, 22):
        w = 16 * images
        print(f"  {images:2d} active images = {w:3d} words = {11*w:4d} digit variables: "
              f"Jensen lower bound Gamma >= 2^{128 - b*w:.0f}; first-moment bound of the note (Q-1)W(0) = 2^{128 - 0.8415*w:.0f}")

    r = [pow(8, 2**tt, q) for tt in range(8)]
    rho8 = [((x * pow(1 + x, q - 2, q)) % q, 0, 0, 0) for x in r]
    wh = eq_weights(rho8)
    assert all(wh[h] == kmul(wh[0], (pow(8, h, q), 0, 0, 0)) for h in range(256)) and wh[0] != (0, 0, 0, 0)
    wi = eq_weights([rnd() for _ in range(4)])
    aa = rnd()
    t = [kmul(aa, kmul(wh[17 + l], wi[5]))[0] for l in range(11)]
    kk = (-t[0]) % q
    far = sum(abs(((8 * x / q) + 0.5) % 1 - 0.5) / 8 > 1 / 32 for x in t)
    print(f"aligned point rho_t = r_t/(1+r_t), r_t = 8^(2^t): beta_h = 8^h beta_0 for all 256 h (checked in F_q); "
          f"a random word there has |Phi(a, k)| = {exact_phi(t, [kk])[0]:.12f} at k = -t_0, "
          f"with {far} of its 11 phases further than 1/32 from every multiple of 1/8")


if __name__ == "__main__":
    main()
