import argparse
import csv
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "universal"))
from bridge import choices

assert __debug__
ROWS = [6, 7, 8, 9, 10]
MEAN = np.array([-0.5] * 16 + [-1.0] * 48 + [-0.5] * 16 + [0.0] * 48)
TWIST = np.exp(1j * np.arange(128) * np.pi / 128)
WEIGHT = np.tile([1, 2, 2, 2], 32)
GROUP = np.tile(2 * np.eye(4) - 0.25, (12, 12))
COUNT = 12 * 512


def freq(x):
    return np.fft.ifft(x * TWIST, axis=-1) * 128


def group(x):
    return x.reshape(*x.shape[:-1], 4, 32).swapaxes(-2, -1)


def inputs(folder, fifth):
    z = np.fromfile(folder / "L3_n0_z.i32", dtype="<i4").reshape(512, 128)
    mask = np.fromfile(folder / "L3_n0_mask", dtype="<i4").reshape(12, 63)
    assert (mask[:, 0] == 31).all()
    c = np.zeros((12, 128))
    c[np.arange(12)[:, None], mask[:, 1::2]] = mask[:, 2::2]
    assert ((c * c).sum(1) == 31).all()
    u = np.zeros((COUNT, 128))
    u[:5904] = np.fromfile(folder / "L3_n0_input.i8", dtype=np.int8).reshape(5904, 128)
    x = u.reshape(12, 512, 128)
    cv = freq(c)
    y = np.einsum("ijf,if->jf", freq(x), cv)
    assert np.max(abs(y - freq(z))) < 1e-6
    for j in range(512):
        if not (208 <= j < 224 or fifth and 32 <= j < 80):
            x[choices[4][j // 16], j] = MEAN
    if fifth:
        x[11, 32:80] = MEAN
    G = gram(x, cv)
    u[3312:5712] = MEAN
    G0 = gram(x, cv)
    return G0, 2 * G - G0


def gram(x, cv):
    v = freq(x)
    d = group(v).transpose(2, 0, 3, 1)[:16].reshape(16, 48, 512)
    B = (d.conj() @ d.swapaxes(1, 2)) * GROUP / 1e6
    ck = group(cv).transpose(1, 0, 2)[:16].reshape(16, 48) / np.sqrt(128)
    check = 2 * np.einsum("gi,gij,gj->", ck.conj(), B, ck).real
    zhat = np.einsum("ijf,if->jf", v, cv)
    z = np.fft.fft(zhat) / TWIST / 128
    assert abs(check - (abs(z) ** 2 * WEIGHT).sum() / 1e6) < 1e-7
    E = (x**2).sum((1, 2)) * 1.75 / 1e6
    return B - np.diag(np.repeat(E, 4))


def prices(C, rows):
    w, X = np.linalg.eigh(C)
    i = np.argmax(w[:, -1])
    u = X[i, :, -1]
    lam = w[i, -1]
    P = u.reshape(12, 4)
    q = abs(np.fft.fft(P, axis=1) / 8) ** 2
    assert abs(q.sum() * 32 - 2) < 1e-12
    axes = np.zeros((12, 128), dtype=complex)
    axes[:, i::32] = P
    sites = np.fft.fft(axes, axis=1) / TWIST / 8
    assert np.max(abs(abs(sites) ** 2 - np.tile(q, (1, 32)))) < 1e-12
    assert abs((sites.real**4).sum() - 12 * (q**2).sum()) < 1e-12
    assert abs((sites.real**2).sum() - 1) < 1e-12
    R = C.copy()
    R[i] -= lam * np.outer(u, u.conj())
    H = R.reshape(16, 12, 4, 12, 4)
    ii = np.arange(12)
    h, Z = np.linalg.eigh(H[:, ii, :, ii, :].transpose(1, 0, 2, 3))
    D = (Z * np.maximum(0, -h)[:, :, None, :]) @ Z.conj().swapaxes(-1, -2)
    V = H.copy()
    V[:, ii, :, ii, :] += D.transpose(1, 0, 2, 3)
    W = V.reshape(C.shape)
    Wr = W.reshape(16, 12, 4, 48)
    b = np.maximum(h, 0)
    dp = (D[i] @ P[:, :, None])[:, :, 0]
    return {
        "lam": lam,
        "tr": 2 * np.trace(W, axis1=-2, axis2=-1).real.sum(),
        "sq": 2 * (abs(W) ** 2).sum(),
        "op": abs(np.linalg.eigvalsh(W)).max(),
        "el": np.vdot(P, dp).real,
        "hp": np.linalg.norm(dp),
        "h": (2 * b.sum((0, 2)))[rows].max(),
        "v": b[:, rows].max(),
        "q": (2 * (abs(Wr) ** 2).sum((0, 2, 3)))[rows].max(),
        "alpha": (abs(P) ** 2).sum(1)[rows].max(),
        "fourth": 12 * (q**2).sum(),
        "peak": q.max(),
        "pin": q[:, -2].sum(),
        "absent": q[:, -1].sum(),
        "both": q[:, -2:].sum(),
    }


def write(runs, fifth):
    out = None
    for folder in sorted(runs.iterdir()):
        if not (folder / "L3_n0_input.i8").is_file() or folder.name.startswith("zero-"):
            continue
        for i, C in enumerate(inputs(folder, fifth)):
            row = prices(C, [*ROWS, 11] if fifth else ROWS)
            if out is None:
                out = csv.writer(sys.stdout, lineterminator="\n")
                out.writerow(["run", "matrix", *row])
            out.writerow([folder.name, i, *[f"{v:.9f}" for v in row.values()]])


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("runs", type=Path)
    ap.add_argument("--fifth", action="store_true")
    args = ap.parse_args()
    write(args.runs, args.fifth)
