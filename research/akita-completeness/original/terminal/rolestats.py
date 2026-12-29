import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from coherentstats import basis
from leafstats import D, counts, images, load
from roleprice import cap, grade, limits, profiles, top
from shapeinputs import MEAN, TWIST

assert __debug__

rr = np.arange(768).reshape(16, 12, 4).transpose(1, 0, 2).reshape(12, 64)


def ystat(d):
    p = np.fromfile(d / "L3_n0_input.i8", dtype=np.int8).reshape(-1, 128)
    m = MEAN @ TWIST
    g = (
        3.5
        * 0.625
        * (4 * 0.625 + 1.05 + 4 + 0.53 * 272 / 512)
        / (1e6 * (6 * 0.625**2 + 1.05**2 + 4 + 0.53**2))
    )
    chi = (
        g
        * (
            m.conjugate() * (p[:3072].sum(axis=0) @ TWIST - 2048 * m * (1 - 8.5 / 256))
        ).real
    )
    a = np.fromfile(d / "L2_n0_z.i32", dtype="<i4").reshape(-1, 128)
    low = (a + 8) % 16 - 8
    k = (a - low) // 16
    mm = (k + 8) % 16 - 8
    h = (k - mm) // 16
    q = g * (m.conjugate() * np.sum((low + mm + h + 1 - 8.5 / 256) @ basis())).real
    assert abs(chi - q) < 1e-6, (chi, q)
    L = g * (m.conjugate() * np.sum((low + 0.5) @ basis())).real
    N = g * (m.conjugate() * np.sum((mm + 0.5) @ basis())).real
    a = 1024 * g * abs(m) ** 2
    d = 0.03822 * ((273 * a / 256 - chi + 1.5 * (L + N)) ** 2 + 0.75 * (L - N) ** 2)
    return chi, d


def prepare(B, K, mu, q, U, d):
    C = np.zeros((768, 768), complex)
    for j, block in enumerate(B):
        C[48 * j : 48 * (j + 1), 48 * j : 48 * (j + 1)] = block
    C -= mu / 64 * np.outer(K.ravel(), K.ravel().conjugate())
    C -= (U * np.array([q, d, d])) @ U.conj().T
    block = C[rr[:, :, None], rr[:, None, :]]
    r, S = np.linalg.eigh(block)
    Fn = (S * np.maximum(-r, 0)[:, None, :]) @ S.conj().swapaxes(-1, -2)
    C[rr[:, :, None], rr[:, None, :]] += Fn
    return C


def scalar(C, U):
    tr = 2 * np.diag(C).real[rr].sum(-1)
    sq = 2 * np.abs(C) ** 2
    sq = sq.reshape(16, 12, 4, 16, 12, 4).sum((0, 2, 3, 5))
    H = U[rr]
    X = C[rr[:, None, :, None], rr[None, :, None, :]] @ H[None, :, :, :]
    V = H.conj().transpose(0, 2, 1)[:, None] @ X
    A = np.einsum("jika,jhkb->jihab", X.conj(), X)
    assert np.linalg.norm(U.conj().T @ C @ U - V.sum((0, 1))) < 1e-7
    assert np.linalg.norm((C @ U).conj().T @ (C @ U) - A.sum((0, 1, 2))) < 1e-7
    return tr, sq, V, A


def data(x, source, r, U, d):
    mu = float(profiles[r][0])
    t = float(top)
    q = float(cap(r, x)) - (0.65 if r == 2 else 0)
    M, T, E = source
    W = 1 / (1 - np.arange(9) * 2 * t * 21.25 * D / 1e6)
    z = 1 / np.sqrt(1 + mu * np.mean(W[counts] - 1))
    return prepare(
        sum(a * b for a, b in zip(W, M, strict=True)) - E,
        z * sum(a * b for a, b in zip(W, T, strict=True)),
        mu,
        q,
        U,
        d,
    )


def report(dat, n, g):
    tr, sq, V, A = dat
    masks = list(combinations(range(6, 12), n))
    v = np.ones((len(masks), 12))
    for i, M in enumerate(masks):
        v[i, list(M)] = 1 / (1 - g)
    y = np.einsum("ri,ij,rj->r", v, sq, v)
    z = np.linalg.eigvalsh(
        np.einsum("ri,ijab,rj->rab", v, V, v) - np.diag([0, 1.9, 1.9])
    )
    a = np.linalg.eigvalsh(np.einsum("ri,rj,rk,ijkab->rab", v, v, v, A))
    return np.array([(v @ tr).max(), y.max(), z.max(), a.max()])


def collect(path):
    worst = np.zeros((3, 4))
    count = 0
    for folder in sorted(path.iterdir()):
        if folder.name.startswith("zero") or not (folder / "L3_n0_input.i8").exists():
            continue
        count += 1
        z, d = ystat(folder)
        x = float(z)
        U = np.zeros(768, complex)
        U[:48:4] = [0.625 + x / 21.75] * 6 + [1.05] + [1] * 4 + [0.53]
        U /= np.linalg.norm(U)
        T = np.zeros(768, complex)
        T[:24:4] = np.exp(2j * np.pi * np.arange(6) / 3) / np.sqrt(6)
        U = np.column_stack([U, T, T.conj()])
        source = load(folder, images, counts)[0]
        for r in range(3):
            vals = scalar(data(x, source, r, U, d), U)
            for h, i in [*((0, i) for i in range(1, 11)), (1, 1)]:
                _, g, n = grade(i, h)
                lhs = report(vals, n, float(g))
                rhs = np.array(limits(g, n), float)
                rhs[0] -= 3 * min(d, 15)
                worst[r] = np.maximum(worst[r], lhs / rhs)
    assert count == 63
    print(count, np.round(worst, 6), flush=True)
    assert worst.max() < 1


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        collect(Path(arg))
