import sys
from pathlib import Path

import numpy as np
from anchorstats import prepare, report, scalar, ystat
from leafstats import counts, images, load
from roleprice import cap, grade, limits, profiles
from shapeinputs import freq, group
from spectrumcap import op
from traceplane import alpha

assert __debug__


def variance(B, K, mu):
    h = group(freq(np.eye(128)[:64])).transpose(1, 0, 2)[::2].transpose(
        1, 0, 2
    ).reshape(64, 64) / np.sqrt(128)
    f = h.reshape(64, 16, 4)
    y = B.reshape(16, 12, 4, 12, 4)
    diag = np.einsum("abc,bdcde,abe->da", f.conj(), y, f, optimize=True)
    score = K.reshape(16, 12, 4).transpose(1, 0, 2).reshape(12, 64) @ h.conj().T
    x = 2 * (diag.real - mu / 64 * np.abs(score) ** 2)
    return 2 * ((x - x.mean(1)[:, None]) ** 2).sum(1)


def collect(path):
    worst = np.zeros((2, 3, 6))
    A = float(alpha)
    count = 0
    for folder in sorted(path.iterdir()):
        if folder.name.startswith("zero") or not (folder / "L3_n0_input.i8").exists():
            continue
        count += 1
        x, d = ystat(folder)
        U = np.zeros(768, complex)
        U[:48:4] = [0.625 + x / 21.75] * 6 + [1.05] + [1] * 4 + [0.53]
        U /= np.linalg.norm(U)
        T = np.zeros(768, complex)
        T[:24:4] = np.exp(2j * np.pi * np.arange(6) / 3) / np.sqrt(6)
        U = np.column_stack([U, T, T.conj()])
        M, T, E = load(folder, images, counts)[0]
        for a, t in enumerate((0.091, 0.05)):
            w = 1 / (1 - np.array([*op, 0, 0, 0, 2 * op[4]]) * 2 * t * 21.25 / 1e6)
            B = sum(b * m for b, m in zip(w, M, strict=True)) - E
            F = sum(b * m for b, m in zip(w, T, strict=True))
            for r in range(3):
                mu = float(profiles[r][0])
                q = float(cap(r, x))
                K = F / np.sqrt(1 + mu * np.mean(w[counts] - 1))
                delta = variance(B, K, mu)
                V, _, H = prepare(B / A, K / np.sqrt(A), mu, q, U, d)
                vals = scalar(V, U)
                for h, i in [*((0, i) for i in range(1, 11)), (1, 1)]:
                    _, g, n = grade(i, h)
                    rhs = np.array(limits(g, n), float)
                    lhs = report(vals, n, float(g), rhs)
                    rhs[0] = 2
                    lhs[0] = delta.sum() + float(g / (1 - g)) * sum(
                        sorted(delta[6:], reverse=True)[:n]
                    )
                    rhs = np.append(rhs, [42, 8])
                    lhs = np.append(lhs, [H.sum(), H.max()])
                    worst[a, r] = np.maximum(worst[a, r], lhs / rhs)
    assert count == 63
    print(count, np.round(worst, 6), flush=True)
    assert worst.max() < 1


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        collect(Path(arg))
