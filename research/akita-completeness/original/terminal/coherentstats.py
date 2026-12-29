import itertools
import math
import sys
from pathlib import Path

import numpy as np
from coherent import P, mu, raw
from quarticstats import u
from shapeinputs import GROUP, MEAN, TWIST, WEIGHT, choices, freq, group


def basis():
    h = np.zeros(128, dtype=complex)
    for i in range(128):
        off = 4 * (i % 16)
        j = i // 16 % 4
        if j == 0:
            h[off + i // 64 * 64] += TWIST[i]
        else:
            h[off + j + i // 64 * 64] += TWIST[i]
            h[off + 4 - j + (1 - i // 64) * 64] += TWIST[i] * (1 - 2 * (i // 64))
    assert np.max(abs(h[64:] - 1j * h[:64])) < 1e-9
    return h


def spectrum(x, c):
    v = freq(x)
    b = group(v).transpose(2, 0, 3, 1)[::2].reshape(16, 48, 512)
    A = (b.conj() @ b.swapaxes(1, 2)) * GROUP / 1e6
    cc = group(freq(c)).transpose(1, 0, 2)[::2].reshape(16, 48) / np.sqrt(128)
    h = basis()
    a = group(np.fft.fft(h / TWIST))[::2]
    t = (a[:, None, :] * b.reshape(16, 12, 4, -1).sum(-1)).reshape(16, 48)
    t /= np.sqrt(128 * 512 * 1e6 * 2)
    y = np.fft.fft(np.einsum("ijf,if->jf", v, freq(c))) / TWIST / 128
    assert np.allclose((t * cc).sum(), (y @ h).sum() / np.sqrt(512 * 1e6 * 2))
    assert (
        abs(
            2 * np.einsum("gi,gij,gj->", cc.conj(), A, cc).real
            - (abs(y) ** 2 * WEIGHT).sum() / 1e6
        )
        < 1e-7
    )
    E = (x * x).sum((1, 2)) * 1.75 / 1e6
    return A - np.diag(np.repeat(E, 4)), t.conj()


def data(folder):
    x = np.zeros((6144, 128))
    x[:5904] = np.fromfile(folder / "L3_n0_input.i8", dtype=np.int8).reshape(-1, 128)
    c = np.random.default_rng(413).normal(size=(12, 128))
    for j in range(512):
        if not 208 <= j < 224:
            x[512 * (11 if 32 <= j < 80 else choices[4][j // 16]) + j] = MEAN
    A, W = spectrum(x.reshape(12, 512, 128), c)
    x[3312:5712] = MEAN
    B, V = spectrum(x.reshape(12, 512, 128), c)
    return (B, V), (2 * A - B, W, V)


def grade(i, high):
    step = 60 if high else P.steps[i]
    d = min(7, i if i < 9 else i - 3)
    t = math.ceil(raw(step, P.m.maxj[d], 1)[0] * 10**13) / 1e7
    g = (55 if high else P.gamma[i]) / 100 if i != 8 else 0
    n = 0 if i == 8 else 1 + (i >= 9)
    return t, g, n


def residual(vals, rare, q):
    C, *T = vals
    H = C.copy()
    H[0] -= q * np.outer(u, u)
    i = np.arange(12)
    D = H.reshape(16, 12, 4, 12, 4)
    V = D[:, i, :, i, :]
    l, S = np.linalg.eigh(V)
    delta = (S * np.maximum(-l, 0)[:, :, None, :]) @ S.conj().swapaxes(-1, -2)
    D[:, i, :, i, :] += delta
    B = np.zeros((16, 48, 1), complex)
    B[0, :, 0] = u
    costs = [0]
    if rare:
        a = (2 if len(T) == 2 else 1) * float(mu) / 64
        V = np.concatenate(
            [
                T[0][:, :, None],
                np.repeat(np.eye(12), 4, axis=0)[None] * T[0][:, :, None],
            ],
            axis=-1,
        )
        B = np.concatenate([B, V], axis=2)
        costs += [-a] + [a] * 12
        if len(T) == 2:
            B = np.concatenate([B, T[1][:, :, None]], axis=2)
            costs += [a / 2]
    return H, B, np.array(costs)


def charge(A, grades, t, g, n):
    H, B, z = A
    h = np.ones((len(grades), 12))
    for j, r in enumerate(grades):
        h[j, list(r)] = 1 / (1 - g)
    d = np.repeat(np.sqrt(h), 4, axis=1)
    S = H[None] * d[:, None, :, None] * d[:, None, None, :]
    R = B[None] * d[:, None, :, None]
    x = 2 * t * 0.2625
    L = np.eye(48) - x * S
    T = np.linalg.solve(L, R)
    Y = (R.conj().swapaxes(-1, -2) @ T).sum(1)
    F = np.eye(len(z)) - x * Y * z
    M = np.linalg.solve(F, Y)
    assert np.all(np.isfinite(np.linalg.cholesky(L)))
    norms = np.linalg.eigvalsh(Y)
    assert np.min(norms) > -1e-8 and np.min(1 - x * max(z) * norms) > 0
    with np.errstate(all="ignore"):
        a = np.linalg.slogdet(F)
        b = np.linalg.slogdet(L)
    assert np.max(abs(1 - a[0])) < 1e-8 and np.max(abs(1 - b[0])) < 1e-8
    det = -a[1] - b[1].sum(1)
    assert np.all(np.isfinite(det))
    b = M[:, 0, 0].real
    return det, b


def collect(runs):
    lines = {}
    n = 0
    for folder in sorted(runs.iterdir()):
        if folder.name.startswith("zero") or not (folder / "L3_n0_input.i8").is_file():
            continue
        n += 1
        G = data(folder)
        for rare in [True, False]:
            q = 20 if rare else 23
            vals = [residual(v, rare, q) for v in G]
            for high in [False, True]:
                for i in range(1, 9 if high else 11):
                    t, g, k = grade(i, high)
                    pp = list(itertools.combinations(range(6, 12), k))
                    b0 = np.array(
                        [
                            1 + g / (1 - g) * sum(u.real[4 * r] ** 2 for r in p)
                            for p in pp
                        ]
                    )
                    line = []
                    for v in vals:
                        det, b = charge(v, pp, t, g, k)
                        b = np.maximum(b, b0)
                        line.extend([det.max(), b.max()])
                    key = (rare, high, i)
                    lines[key] = np.maximum(lines.get(key, np.zeros(4)), line)
    assert n == 63
    for k, s in lines.items():
        print(
            int(k[0]),
            int(k[1]),
            k[2],
            *[math.ceil(1000 * x) for x in s],
            flush=True,
        )


if __name__ == "__main__":
    collect(Path(sys.argv[1]))
