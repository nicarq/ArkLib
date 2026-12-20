"""Toy model of the point route with the setup fixed (point.md, sections 3 and 4).

Field F_p with p = 251, balanced base-4 digits (four planes), a point of n = 3 coordinates,
W source words e_w(rho) = multilinear extension of a fixed digit table, and second-layer
coordinates X_k = sum_{w,d} c[k,w,d] * digit_d(e_w) mod p with fixed "setup" coefficients c.
Every point of F_p^3 is enumerated, so all numbers are exact population values, not samples.
"""
import numpy as np

P, N, W, K = 251, 3, 16, 8
RADIX, PLANES = 4, 4
TOP = (RADIX**PLANES - 1) // (RADIX - 1)  # 85: balanced strings cover [-2*85, 85]


def digits(x):
    """Balanced base-4 digits of residues x in [0, p), canonical representative in [-165, 85]."""
    v = np.where(x > TOP, x - P, x).astype(np.int64)
    out = []
    for _ in range(PLANES):
        d = ((v + 2) % RADIX) - 2
        out.append(d)
        v = (v - d) // RADIX
    assert not v.any()
    return out


def points():
    g = np.arange(P, dtype=np.int64)
    return [a.ravel() for a in np.meshgrid(g, g, g, indexing="ij")]


def mle(table, rho):
    acc = np.zeros_like(rho[0])
    for c in range(1 << N):
        w = np.ones_like(rho[0])
        for i in range(N):
            w = w * (rho[i] if (c >> i) & 1 else (1 - rho[i])) % P
        acc = (acc + int(table[c]) * w) % P
    return acc


def char_abs(values, freq):
    """|E psi(freq * values / p)| over the whole population."""
    hist = np.bincount((freq * values) % P, minlength=P)
    return abs(np.fft.fft(hist)[1]) / hist.sum()


def uniform_reference():
    d0 = digits(np.arange(P))[0].astype(float) ** 2
    m = [np.mean((d0 - d0.mean()) ** r) for r in (1, 2, 3, 4)]
    mean = K * d0.mean()
    var = K * m[1]
    third = K * m[2]
    fourth = K * m[3] + 3 * K * (K - 1) * m[1] ** 2
    return mean, var, third, fourth


def l1_norm(c):
    """Fourier L1 norm on F_p of e -> psi(sum_d c_d digit_d(e) / p)."""
    ds = digits(np.arange(P))
    phase = sum(int(c[d]) * ds[d] for d in range(PLANES)) % P
    g = np.exp(2j * np.pi * phase / P)
    return np.abs(np.fft.fft(g)).sum() / P


def main():
    rng = np.random.default_rng(20261219)
    rho = points()
    total = P**N
    print(f"p={P} point coordinates={N} points={total} source words={W} output coordinates={K}")
    print(f"point entropy {N*np.log2(P):.1f} bits, one output vector {K*np.log2(P):.1f} bits")

    print("\n-- layer 1: source words, setup fixed")
    tables = rng.integers(-2, 2, size=(W, 1 << N))
    e = [mle(tables[w], rho) for w in range(W)]
    worst = 0.0
    for _ in range(200):
        w1, w2 = rng.choice(W, 2, replace=False)
        f1, f2 = rng.integers(1, P, 2)
        worst = max(worst, char_abs((int(f1) * e[w1] + int(f2) * e[w2]) % P, 1))
    print(f"largest |character| over 200 random two-word frequencies: {worst:.5f}"
          f"  (bound (n-1)/p = {(N-1)/P:.5f})")
    const = np.tile(rng.integers(-2, 2, size=(1, 1)), (1, 1 << N))[0]
    print(f"constant table: word takes {len(np.unique(mle(const, rho)))} value (degenerate case)")

    print("\n-- layer 2: second-layer coordinates, setup fixed, all points enumerated")
    ref = uniform_reference()
    print("reference (independent uniform coordinates): mean %.4f var %.3f third %.2f fourth %.1f" % ref)
    dig = [digits(x) for x in e]
    for trial in range(4):
        c = rng.integers(0, P, size=(K, W, PLANES))
        X = []
        for k in range(K):
            acc = np.zeros(total, dtype=np.int64)
            for w in range(W):
                for d in range(PLANES):
                    acc += int(c[k, w, d]) * dig[w][d]
            X.append(acc % P)
        chi = max(((np.bincount(x, minlength=P) - total / P) ** 2 / (total / P)).sum() for x in X)
        pair = np.bincount(X[0] * P + X[1], minlength=P * P)
        chi2 = ((pair - total / P**2) ** 2 / (total / P**2)).sum()
        chars = [char_abs(X[k], f) for k in range(K) for f in (1, 2, 3, 5, 7, 11)]
        energy = sum(digits(x)[0].astype(float) ** 2 for x in X)
        mu = energy.mean()
        cm = [np.mean((energy - mu) ** r) for r in (2, 3, 4)]
        print(f"setup {trial}: max chi2 one coordinate {chi:.0f} (dof {P-1}),"
              f" pair chi2 {chi2:.0f} (dof {P*P-1}), max |character| {max(chars):.2e}"
              f" (random level {total**-0.5:.2e})")
        print(f"          energy mean {mu:.4f} var {cm[0]:.3f} third {cm[1]:.2f} fourth {cm[2]:.1f}")

    print("\n-- why the character route stops at the second layer")
    norms = [l1_norm(rng.integers(1, P, PLANES)) for _ in range(200)]
    sq = digits(np.arange(P))[0].astype(float) ** 2
    small = np.abs(np.fft.fft(sq - sq.mean())).sum() / P
    print(f"Fourier L1 norm of one word's factor psi(sum_d c_d digit_d): mean {np.mean(norms):.2f},"
          f" sqrt(p) = {P**0.5:.2f}")
    print(f"Fourier L1 norm of a centred squared low digit: {small:.2f}")
    budget = np.log((P) / (N - 1)) / np.log(np.mean(norms))
    print(f"words the bias (n-1)/p can pay for: {budget:.2f} of {W}")
    q = 2**32 - 99
    bias = 4 * np.log2(q) - np.log2(11)
    ratio = np.mean(norms) / P**0.5
    low, high = 8 * 0.423, np.log2(0.886 * q**0.5)
    print(f"real parameters: bias 11/q^4 = 2^-{bias:.1f}; norm per word between 2^{low:.1f}"
          f" (lower bound 1/max coefficient, rate.py) and 2^{high:.1f} (random unimodular function);"
          f" toy ratio to sqrt(p) is {ratio:.2f}")
    print(f"so the bias pays for between {bias/high:.1f} and {bias/low:.1f} of 16384 words")
    print(f"real entropy: point 12*128 = 1536 bits, one image 128*32 = 4096 bits")


if __name__ == "__main__":
    main()
