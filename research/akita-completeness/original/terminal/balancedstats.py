import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from anchorstats import rr, scalar, ystat
from balanced import alpha
from outerstats import design, load
from roleprice import cap, limits, profiles
from shapeinputs import freq, group
from spectrumcap import op

assert __debug__
sets = [list(combinations(range(6, 12), n)) for n in (1, 2)]
h = group(freq(np.eye(128)[:64])).transpose(1, 0, 2)[::2].transpose(1, 0, 2).reshape(
    64, 64
) / np.sqrt(128)


def normalize(B, K, mu, q, U, d):
    C = np.zeros((768, 768), complex)
    for j, block in enumerate(B):
        C[48 * j : 48 * (j + 1), 48 * j : 48 * (j + 1)] = block
    for k, c in K:
        C -= mu / 64 * c * np.outer(k.ravel(), k.ravel().conjugate())
    C /= float(alpha)
    C -= (U * np.array([q, d, d])) @ U.conj().T
    block = C[rr[:, :, None], rr[:, None, :]]
    actual = 2 * np.diagonal(h.conj() @ block @ h.T, axis1=-1, axis2=-2).real
    variation = 2 * float(alpha) ** 2 * ((actual - actual.mean(1)[:, None]) ** 2).sum(1)
    diag = 2 * (h.T * actual[:, None, :]) @ h.conj()
    C[rr[:, :, None], rr[:, None, :]] -= diag
    clip = 2 * np.linalg.norm(block - diag, axis=(1, 2)) ** 2
    return C, variation, clip


def matrix(source, counts, t):
    M, T, E = source
    w = 1 / (1 - np.array([*op, 0, 0, 0, 2 * op[4]]) * 2 * t * 21.25 / 1e6)
    w = w[: len(M)]
    return (
        sum(b * m for b, m in zip(w, M, strict=True)) - E,
        sum(b * m for b, m in zip(w, T, strict=True)),
        np.mean(w[counts] - 1),
    )


def directions(folder):
    x, d = ystat(folder)
    U = np.zeros(768, complex)
    U[:48:4] = [0.625 + x / 21.75] * 6 + [1.05] + [1] * 4 + [0.53]
    U /= np.linalg.norm(U)
    T = np.zeros(768, complex)
    T[:24:4] = np.exp(2j * np.pi * np.arange(6) / 3) / np.sqrt(6)
    return np.column_stack([U, T, T.conj()]), x, d


def upper(v):
    return np.linalg.eigvalsh(v).max()


identity = np.eye(768)
Q = np.diag([0, 1.9, 1.9])


def spectral(V):
    np.linalg.cholesky(10 * identity - V)
    marked = np.linalg.inv(identity - 0.1 * V)
    for g, rows in zip((0.73, 0.55), sets, strict=True):
        A = rr[np.array(rows)].reshape(len(rows), -1)
        m = marked[A[:, :, None], A[:, None, :]]
        np.linalg.cholesky(np.eye(m.shape[-1]) - g * m)


def designrows():
    rows = []
    for n, gs in [
        (0, [0]),
        (1, [0.73, 0.7, 0.66, 0.62, 0.59, 0.55, 0.52, 0.47]),
        (2, [0.55, 0.53, 0.49]),
    ]:
        for g in gs:
            _, L, c, w = map(float, limits(g, n))
            u = n * g / (1 - g)
            for M in sets[n - 1] if n else [()]:
                v = np.ones(12)
                v[list(M)] = 1 / (1 - g)
                rows.append([*v, L + 295 + 120 * u, c, w, L, 6 if n == 0 else 10, u])
    return np.array(rows)


rows = designrows()
v = rows[:, :12]
lim, cost, width, L, f, u = rows[:, 12:].T
W1 = v[:, :, None] * v[:, None, :]
W2 = (W1[:, :, :, None] * v[:, None, None, :]).reshape(len(v), -1)


def test(V, U, H):
    _, sq, B, A = scalar(V, U)
    a = (W1.reshape(len(v), -1) @ sq.ravel()) / lim
    b = (W1.reshape(len(v), -1) @ B.reshape(-1, 9)).reshape(-1, 3, 3)
    c = (W2 @ A.reshape(-1, 9)).reshape(-1, 3, 3)
    block = V[rr[:, :, None], rr[:, None, :]]
    d = 2 * np.linalg.norm(block, axis=(1, 2)) ** 2
    if H is not None:
        assert np.max(abs(d - H)) < 1e-7
    return a, b, c, d[None, :]


def candidate(B, A, t):
    s = 0.525 * t
    J = 1 / (1 - s * f)
    old = 1 / (1 - s * np.sqrt(L / 2))
    return np.linalg.eigvalsh(B + (s * J)[:, None, None] * A - Q)[:, -1] / (
        cost + s * old * width
    )


def trial(V, U, H, A, t):
    r = test(V, U, H)
    plus = test(V + A, U, None)
    minus = test(V - A, U, None)

    def get(h):
        def poly(x, y, z):
            a = h.reshape(len(h), *([1] * (x.ndim - 1)))
            return x + a * ((y - z) / 2 + a * ((y + z) / 2 - x))

        y, B, W, S = [poly(x, y, z) for x, y, z in zip(r, plus, minus, strict=True)]
        return y, candidate(B, W, t), S

    return get


def angular(V, U, t):
    s = 0.566 * t
    J = 1 / (1 - s * 6)
    J0 = 1 / (1 - s * np.sqrt(245 / 2))
    X = V @ U
    Y = V @ X
    powers = [a.conj().T @ b for a, b in [(U, X), (X, X), (X, Y), (Y, Y)]]
    d = powers[0] + s * powers[1] + s * s * powers[2] + s**3 * J * powers[3]
    a = upper(d - Q) / (0.6 + s * J0 * 5.5)
    grad = powers[1] + 2 * s * powers[2] + s * s * (3 - 2 * s * 6) * J * J * powers[3]
    cross = upper(grad) / (J0 * J0 * 5.5)
    if cross > 0.95:
        T = np.linalg.solve(identity - s * V, X)
        T -= U[:, 1:] @ (U[:, 1:].conj().T @ T)
        T[:, 0] += max(0, -np.vdot(U[:, 0], T[:, 0]).real) * U[:, 0]
        cross = min(cross, upper(T.conj().T @ T) / (J0 * J0 * 5.5))
    return a, cross


def evaluate(source, center, counts, directions, active, r, t, verify):
    U, x, d = directions
    m0, k0, z = matrix(center, counts, t)
    m, K, z = matrix(source, counts, t)
    mu = float(profiles[r][0])
    q = float(cap(r, x))
    mu /= 1 + mu * z
    offset = (0.2, 0.2, 0.05)[r] if active else (0.38, 0.46, 0.22)[r]
    results = []
    base = np.outer(U[:, 0], U[:, 0].conj())
    diag = np.diag(
        np.repeat(np.abs(U[rr][:, :, 0]).sum(axis=1) ** 2 / 64, 64)
        .reshape(12, 16, 4)
        .transpose(1, 0, 2)
        .ravel()
    )
    shift = base - diag
    for b, a, k in [(m0, [(k0, 1)], 1), (2 * m - m0, [(K, 2), (k0, -1)], -1)]:
        V, T, H = normalize(b, a, mu, q - offset * k, U, d)
        curve = trial(V, U, H, k * shift, t)
        if k > 0:
            low = np.zeros(len(v))
            high = 0 * low if active else 0.23 + 0.46 * u
            for _ in range(7):
                y = (low + high) / 2
                ok = curve(y)[1] < 0.965
                low = np.where(ok, y, low)
                high = np.where(ok, high, y)
        y, z, S = curve(low)
        ac, grad = angular(V + low[0] * k * shift, U, t)
        if verify:
            np.linalg.cholesky(6 * identity - (V + low[0] * k * shift))
            spectral(V + max(low) * (base if k > 0 else diag))
        results.append((v @ T, y, max(max(z), ac), grad, S))
    (a, b, c, e, f0), (g, h, i, j, k) = results
    combined = ((f0 + k) / 2).sum(1) + 17 * (a + g) / 2
    return np.array(
        [
            max((a + g) / 2),
            max((b + h) / 2),
            max(c, i),
            max(e, j),
            combined.max(),
            max(f0.max(), k.max()),
        ]
    )


def collect(path, verify):
    opened, counts = design(False)
    n = 0
    worst = np.zeros((2, 3, 2, 6))
    for folder in sorted(path.iterdir()):
        if folder.name.startswith("zero") or not (folder / "L3_n0_input.i8").exists():
            continue
        n += 1
        dirs = directions(folder)
        source = load(folder, opened, counts)[0]
        for active in (0, 1):
            extra = {
                (6 + i // 64, 8 * (i % 64))
                for i in range(30, 330)
                if ((i - 30) % 10 >= 8 if active else (i - 30) % 10 < 4)
            }
            center = load(folder, opened | extra, counts)[0]
            for r in range(3):
                for j, t in enumerate((0.091, 0.05)):
                    v = evaluate(source, center, counts, dirs, active, r, t, verify)
                    worst[active, r, j] = np.maximum(worst[active, r, j], v)
        if n % 10 == 0:
            print(n, np.round(worst.max((0, 1, 2)), 4), flush=True)
    print(n, np.round(worst, 4), flush=True)
    assert n == 63 and np.all(worst < np.array([72 / 17, 1, 1, 1, 72, 20]))


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        collect(Path(arg), True)
