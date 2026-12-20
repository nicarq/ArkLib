"""Checks of Lemma 1 of eqweights.md (the per-word multiplier).

1. Grid check of the pointwise inequality  U(phi) V(psi) <= G(psi - 8 phi)  that the note proves.
2. Exact small-prime checks of the whole lemma: for a prime p, balanced base-8 digits and the
   centred range, F(t) = max_k |E_u psi(k u + sum_l d_l(u) t_l)| is computed by a discrete
   Fourier transform and compared with  sum_L p_L prod_{l <= L-2} G((t_{l+1} - 8 t_l)/p).
   p = 251 with three digits is exhaustive over the two differences; p = 2039 with four digits is sampled.
3. The counterexample to the single-phase criterion: aligned phases t_l = 8^l t give F = 1.
4. The two-level function H(sigma) = max_phi D(phi) D(8 phi + sigma) on a grid, against G.
"""
import numpy as np


def D8(t):
    t = np.asarray(t, dtype=float)
    s = np.sin(np.pi * t)
    with np.errstate(divide="ignore", invalid="ignore"):
        r = np.abs(np.sin(8 * np.pi * t) / (8 * s))
    return np.where(np.abs(s) < 1e-13, 1.0, r)


def G(s):
    return 1 - (7 / 54) * np.sin(np.pi * np.asarray(s, dtype=float)) ** 2


def dist(x):
    return np.abs((np.asarray(x) + 0.5) % 1.0 - 0.5)


def U(x):
    return np.where(dist(x) <= 1 / 8, D8(x) ** (8 / 9), D8(x) ** 0.5)


def V(x):
    return np.where(dist(x) <= 1 / 8, D8(x) ** (1 / 9), D8(x) ** 0.5)


def grid_check():
    n = 1 << 12
    phi = (np.arange(8 * n) / (8 * n))[:, None]
    worst, where = 0.0, None
    for block in np.array_split(np.arange(n), 64):
        psi = (block / n)[None, :]
        ratio = U(phi) * V(psi) / G(psi - 8 * phi)
        if ratio.max() > worst:
            i, j = np.unravel_index(ratio.argmax(), ratio.shape)
            worst, where = float(ratio.max()), (float(phi[i, 0]), float(psi[0, j]))
    assert worst <= 1 + 1e-12
    print(f"1. grid of {8*n} x {n} points: largest U(phi)V(psi)/G(psi-8phi) = {worst:.12f} at (phi, psi) = {where}")
    rng = np.random.default_rng(3)
    eps = rng.uniform(-0.02, 0.02, size=(2, 2_000_000))
    ratio = U(eps[0]) * V(eps[1]) / G(eps[1] - 8 * eps[0])
    assert ratio.max() <= 1 + 1e-12
    print(f"   2,000,000 random points within 0.02 of the tangency at 0: largest ratio {ratio.max():.12f}")


def digits(p, levels):
    assert all(p % f for f in range(2, int(p**0.5) + 1))
    half = (p - 1) // 2
    u = np.arange(p)
    v = np.where(u > half, u - p, u).astype(np.int64)
    out = []
    for _ in range(levels):
        d = ((v + 4) % 8) - 4
        out.append(d)
        v = (v - d) // 8
    assert not v.any()
    return np.array(out)


def block_weights(p, levels):
    lo, hi = -(p - 1) // 2, (p - 1) // 2
    n = [0] * (levels + 1)

    def visit(level, top):
        a, b = top - 4 * (8**level - 1) // 7, top + 3 * (8**level - 1) // 7
        if b < lo or a > hi:
            return
        if lo <= a and b <= hi:
            n[level] += 1
            return
        for d in range(-4, 4):
            visit(level - 1, top + d * 8 ** (level - 1))

    visit(levels, 0)
    assert sum(c * 8**L for L, c in enumerate(n)) == p
    return np.array([c * 8**L / p for L, c in enumerate(n)])


def multiplier(p, ds, t):
    phase = (ds * np.asarray(t)[:, None]).sum(axis=0) % p
    return np.abs(np.fft.fft(np.exp(2j * np.pi * phase / p))).max() / p


def bound(p, weights, t):
    sig = [((t[l + 1] - 8 * t[l]) % p) / p for l in range(len(t) - 1)]
    g = G(sig)
    return sum(w * np.prod(g[: max(L - 1, 0)]) for L, w in enumerate(weights))


def exhaustive(p, levels):
    ds, weights = digits(p, levels), block_weights(p, levels)
    worst, logs_f, logs_b = 0.0, [], []
    rng = np.random.default_rng(5)
    for s0 in range(p):
        for s1 in range(p):
            t = [0, s0, (s1 + 8 * s0) % p]
            f, b = multiplier(p, ds, t), bound(p, weights, t)
            assert f <= b + 1e-12, (t, f, b)
            worst = max(worst, f / b)
            logs_f.append(np.log2(f)); logs_b.append(np.log2(b))
    for _ in range(200):  # the multiplier depends on the differences only
        t = rng.integers(0, p, size=levels); k = int(rng.integers(0, p))
        shifted = [(int(t[l]) + k * 8**l) % p for l in range(levels)]
        assert abs(multiplier(p, ds, t) - multiplier(p, ds, shifted)) < 1e-12
    print(f"2. p = {p}, {levels} digits, block weights {np.round(weights, 4)}: all {p*p} difference pairs, "
          f"largest F/bound = {worst:.6f}, mean log2 F = {np.mean(logs_f):.4f}, mean log2 bound = {np.mean(logs_b):.4f}")


def sampled(p, levels, count):
    ds, weights = digits(p, levels), block_weights(p, levels)
    rng = np.random.default_rng(11)
    worst, logs_f, logs_b, single = 0.0, [], [], []
    for _ in range(count):
        t = [int(x) for x in rng.integers(0, p, size=levels)]
        f, b = multiplier(p, ds, t), bound(p, weights, t)
        assert f <= b + 1e-12, (t, f, b)
        worst = max(worst, f / b)
        logs_f.append(np.log2(f)); logs_b.append(np.log2(b))
        one = [0] * levels; one[int(rng.integers(0, levels))] = t[0]
        single.append(np.log2(multiplier(p, ds, one)))
    print(f"   p = {p}, {levels} digits, block weights {np.round(weights, 4)}: {count} random phase vectors, "
          f"largest F/bound = {worst:.6f}, mean log2 F = {np.mean(logs_f):.4f}, mean log2 bound = {np.mean(logs_b):.4f}")
    print(f"   same field, one level with a random phase and the others zero: mean log2 F = {np.mean(single):.4f} per level; "
          f"{levels} independent levels would give {levels*np.mean(single):.4f}")
    return ds


def aligned(p, levels):
    ds = digits(p, levels)
    rng = np.random.default_rng(2)
    far = 0
    for _ in range(50):
        t0 = int(rng.integers(1, p))
        t = [(t0 * 8**l) % p for l in range(levels)]
        assert abs(multiplier(p, ds, t) - 1) < 1e-12
        far += sum(bool(dist(8 * x / p) / 8 > 1 / 32) for x in t)
    print(f"3. p = {p}: 50 aligned phase vectors t_l = 8^l t all have F = 1; "
          f"{far} of their {50*levels} phases lie further than 1/32 from every multiple of 1/8")


def two_levels():
    n = 1 << 11
    phi = np.arange(64 * n) / (64 * n)
    d = D8(phi)
    sig = np.arange(n) / n
    H = np.array([(d * D8(8 * phi + s)).max() for s in sig])
    assert np.all(H <= G(sig) + 1e-12)
    print(f"4. two levels, grid of {n} values of sigma: H(0) = {H[0]:.4f}, H(1/2) = {H[n//2]:.4f}, mean H = {H.mean():.4f}, "
          f"mean log2 H = {np.log2(H).mean():.4f}; G(1/2) = {G(0.5):.4f}, mean G = {101/108:.4f}; H <= G at every grid point")


if __name__ == "__main__":
    grid_check()
    exhaustive(251, 3)
    sampled(2039, 4, 20000)
    aligned(2039, 4)
    two_levels()
