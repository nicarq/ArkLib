import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from coherentstats import basis
from leafstats import D, counts, images, load
from roleprice import cap, grade, limits, profiles, top
from shapeinputs import MEAN, TWIST, freq, group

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
    h = group(freq(np.eye(128)[:64])).transpose(1, 0, 2)[::2].transpose(
        1, 0, 2
    ).reshape(64, 64) / np.sqrt(128)
    actual = 2 * np.diagonal(h.conj() @ block @ h.T, axis1=-1, axis2=-2).real
    T = 128 * actual.max(1).sum() + 3.3 * min(d, 15)
    diag = 2 * (h.T * actual[:, None, :]) @ h.conj()
    C[rr[:, :, None], rr[:, None, :]] -= diag
    clip = 2 * np.linalg.norm(block - diag, axis=(1, 2)) ** 2
    assert (
        max(
            abs(
                np.diagonal(h.conj() @ (block - diag) @ h.T, axis1=-1, axis2=-2)
            ).ravel()
        )
        < 1e-7
    )
    return C, T, clip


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


def data(x, source, r, U, d, t):
    mu = float(profiles[r][0])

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


def report(dat, n, g, rhs):
    tr, sq, V, A = dat
    masks = list(combinations(range(6, 12), n))
    v = np.ones((len(masks), 12))
    for i, M in enumerate(masks):
        v[i, list(M)] = 1 / (1 - g)
    y = np.einsum("ri,ij,rj->r", v, sq, v)
    mat = np.einsum("ri,ijab,rj->rab", v, V, v) - np.diag([0, 1.9, 1.9])
    z = np.linalg.eigvalsh(mat)
    W = np.einsum("ri,rj,rk,ijkab->rab", v, v, v, A)
    if n:
        a = np.linalg.eigvalsh(mat + 0.16 * W)
        rhs[3] = rhs[2] + 0.16 * rhs[3]
        assert 0.525 * 0.091 / (1 - 0.525 * 0.091 * np.sqrt(rhs[1] / 2)) <= 0.16
    else:
        a = np.linalg.eigvalsh(W)
    return np.array([(v @ tr).max(), y.max(), z.max(), a.max()])


def collect(path, t, bound):
    worst = np.zeros((3, 6))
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
            V, T, H = data(x, source, r, U, d, t)
            vals = scalar(V, U)
            for h, i in [*((0, i) for i in range(1, 11)), (1, 1)]:
                _, g, n = grade(i, h)
                rhs = np.array(limits(g, n), float)
                lhs = report(vals, n, float(g), rhs)
                rhs[0] = bound
                lhs[0] = T
                rhs = np.append(rhs, [42, 8])
                lhs = np.append(lhs, [H.sum(), H.max()])
                worst[r] = np.maximum(worst[r], lhs / rhs)
    assert count == 63
    print(count, np.round(worst, 6), flush=True)
    assert worst.max() < 1


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        collect(Path(arg), float(top), 94)
        collect(Path(arg), 0.05, 83)
