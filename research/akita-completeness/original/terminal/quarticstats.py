import sys
from pathlib import Path

import numpy as np
from quartic import profiles
from shapeinputs import inputs

assert __debug__
u = np.zeros(48, dtype=complex)
u[::4] = [0.625] * 6 + [1.05] + [1] * 4 + [0.53]
u /= np.linalg.norm(u)
Q = np.eye(48) - np.outer(u, u.conj())


def profile(C):
    a = np.vdot(u, C[0] @ u).real
    z = C[0] @ u
    w = z - a * u
    m = max(a, 22)
    z = m * u + w
    v = z / np.linalg.norm(z)
    lam = np.vdot(z, z).real / m
    q = abs(np.fft.fft(v.reshape(12, 4), axis=1) / 8) ** 2
    R = C.copy()
    R[0] = Q @ C[0] @ Q
    assert (
        np.linalg.norm(
            R[0]
            + lam * np.outer(v, v.conj())
            - C[0]
            - np.outer(w, w.conj()) / m
            - (m - a) * np.outer(u, u.conj())
        )
        < 1e-8
    )
    H = R.reshape(16, 12, 4, 12, 4)
    D = H[:, np.arange(12), :, np.arange(12), :].transpose(1, 0, 2, 3)
    diag = (
        np.fft.fft(np.fft.ifft(D, axis=-1), axis=-2)
        .diagonal(axis1=-1, axis2=-2)
        .real.mean(0)
    )
    assert abs(diag.sum() * 32 + 2 * a) < 1e-6
    b = 31 * (diag.mean(1).sum() + 3 * np.linalg.norm(diag - diag.mean(1)[:, None]))
    assert b >= 31 * diag.max(1).sum()
    return {
        "lam": lam,
        "W": 2 * np.linalg.norm(R) ** 2,
        "f": np.linalg.norm(R @ R) ** 0.5,
        "d": (abs(D @ D) ** 2).sum((0, 2, 3)).max() ** 0.25 + abs(diag).max(),
        "rho": abs(diag).max(),
        "alpha": (abs(v.reshape(12, 4)[6:]) ** 2).sum(1).max(),
        "A": b,
        "q": (2 * (abs(H) ** 2).sum((0, 2, 3, 4)))[6:].max(),
        "v": (abs(D @ D) ** 2).sum((0, 2, 3)).max() ** 0.25,
        "hp": np.linalg.norm(R[0] @ v),
        "ell": np.vdot(v, R[0] @ v).real,
        "fourth": 12 * (q**2).sum(),
        "peak": q.max(),
        "pin": q[:, 2].sum(),
        "absent": q[:, 3].sum(),
        "both": q[:, 2:].sum(),
    }


def check(runs):
    data = [[], []]
    for folder in sorted(runs.iterdir()):
        if not (folder / "L3_n0_input.i8").is_file() or folder.name.startswith("zero-"):
            continue
        for j, C in enumerate(inputs(folder, True)):
            data[j].append(profile(C))
    for j, S in enumerate(data):
        assert len(S) == 63
        bounds = (
            *profiles[j],
            0.20 if j else 0.14,
            0.02,
            0.0013,
            0.003,
            0.015,
            0.015,
            0.032,
        )
        for k, cap in zip(S[0], bounds, strict=True):
            low = k in ("pin", "absent")
            value = (min if low else max)(r[k] for r in S)
            assert value > float(cap) if low else value < float(cap)
            print(j, k, round(float(value), 9), float(cap))


if __name__ == "__main__":
    check(Path(sys.argv[1]))
