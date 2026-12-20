"""Toy check of the digit-coordinate hash (point.md, section 5).

Identity root: the n setup words u_x in F_p are the T0 words, so T0 determines the whole setup.
Leak e = (e_1, e_2), e_g = sum over the digits assigned to group g of digit * beta  (mod p),
with fixed weights beta (the role of the eq weights at a fixed point).  Source s = digits of e.
Output X = sum_x s_x u_x mod p, a hash of the setup keyed by a source that depends on the setup.

All p^n setups are enumerated.  The script checks the inequality of Theorem C,
    p^2 |E[1{e=v} psi(lambda X)]|  <=  Gamma(kappa) = sum_a prod_x |Phi_x(a, kappa_x)|,
and reports how the worst conditional character and the bound decay as n grows.
"""
import itertools
import numpy as np

P, RADIX, PLANES = 13, 4, 2
TOP = (RADIX**PLANES - 1) // (RADIX - 1)  # 5: canonical representatives in [-7, 5]
OMEGA = np.exp(2j * np.pi * np.arange(P) / P)


def digits(x):
    v = np.where(x > TOP, x - P, x).astype(np.int64)
    out = []
    for _ in range(PLANES):
        d = ((v + 2) % RADIX) - 2
        out.append(d)
        v = (v - d) // RADIX
    assert not np.any(v)
    return out


WORD_DIGITS = digits(np.arange(P))


def source(e1, e2, n):
    """n short coefficients read from the digits of the leak, cyclically."""
    planes = digits(e1) + digits(e2)
    return [planes[x % len(planes)] for x in range(n)]


def experiment(n, beta, group):
    grids = np.meshgrid(*[np.arange(P, dtype=np.int64)] * n, indexing="ij")
    u = [g.ravel() for g in grids]
    e = [np.zeros(P**n, dtype=np.int64), np.zeros(P**n, dtype=np.int64)]
    for x in range(n):
        ds = digits(u[x])
        for l in range(PLANES):
            e[group[x][l]] += ds[l] * int(beta[x][l])
    e = [v % P for v in e]
    s = source(e[0], e[1], n)
    X = sum(s[x] * u[x] for x in range(n)) % P
    joint = np.bincount((e[0] * P + e[1]) * P + X, minlength=P**3).reshape(P * P, P).astype(float)
    return joint / P**n


def gamma(n, beta, group, kappa):
    """sum over a in F_p^2 of prod_x |E_u psi(kappa_x u + sum_l d_l(u) a_{g(x,l)} beta_{x,l})|."""
    total = 0.0
    for a in itertools.product(range(P), repeat=2):
        prod = 1.0
        for x in range(n):
            phase = kappa[x] * np.arange(P)
            for l in range(PLANES):
                phase = phase + WORD_DIGITS[l] * a[group[x][l]] * int(beta[x][l])
            prod *= abs(OMEGA[phase % P].mean())
        total += prod
    return total


def analyse(n, beta, group, label):
    joint = experiment(n, beta, group)
    marg = joint.sum(axis=1)
    spectrum = np.abs(np.fft.fft(joint, axis=1))  # |E[1{e=v} psi(lambda X)]| for each v, lambda
    worst_gap, worst_cond, tv = 0.0, 0.0, 0.0
    planes_all = digits(np.arange(P))
    for v in range(P * P):
        e1, e2 = divmod(v, P)
        pl = [planes_all[i][e1] for i in range(PLANES)] + [planes_all[i][e2] for i in range(PLANES)]
        s = [int(pl[x % len(pl)]) for x in range(n)]
        if not any(s):
            continue
        tv += 0.5 * np.abs(joint[v] - marg[v] / P).sum()
        for lam in range(1, P):
            kappa = [(lam * c) % P for c in s]
            lhs = P * P * spectrum[v, lam]
            if lam == 1 or lhs > 0.5 * worst_cond * P * P * marg[v]:
                g = gamma(n, beta, group, kappa)
                assert lhs <= g + 1e-9, (lhs, g)
                if g > 1e-6:
                    worst_gap = max(worst_gap, lhs / g)
            if marg[v] > 0:
                worst_cond = max(worst_cond, spectrum[v, lam] / marg[v])
    unif = 0.5 * np.abs(marg - 1 / P**2).sum()
    print(f"{label:>9} n={n}: leak distance from uniform {unif:.4f}, "
          f"distance of (leak, output) from (leak, uniform) {tv:.4f}, "
          f"worst conditional character {worst_cond:.4f}, largest lhs/Gamma {worst_gap:.3f}")
    return worst_cond


def main():
    rng = np.random.default_rng(7)
    print(f"p={P}, {PLANES} balanced base-{RADIX} digits per word, leak in F_p^2, output in F_p")
    print("Theorem C inequality is asserted for every leak value at lambda = 1 and at the worst cases.")
    for n in (3, 4, 5, 6, 7):
        group = [[(x + l) % 2 for l in range(PLANES)] for x in range(n)]
        worst = [analyse(n, rng.integers(1, P, size=(n, PLANES)), group, "generic")
                 for _ in range(4 if n < 7 else 2)]
        print(f"          n={n}: median worst conditional character {np.median(worst):.4f}")
    print("\nDegenerate weights: beta_{x,l} = 4^l, so each leak is a sum of whole words.")
    for n in (2, 4, 6):
        beta = np.array([[RADIX**l for l in range(PLANES)]] * n)
        group = [[x % 2] * PLANES for x in range(n)]
        analyse(n, beta, group, "aligned")


if __name__ == "__main__":
    main()
