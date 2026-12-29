import math
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from coherent import mu
from coherentstats import basis, charge, residual
from outerplane import fresh, grade
from quarticstats import u
from shapeinputs import GROUP, MEAN, TWIST, WEIGHT, choices, freq, group

assert __debug__
primary = {
    (11 if 32 <= j < 80 else choices[4][j // 16], j)
    for j in range(0, 512, 8)
    if not 208 <= j < 224
}
assert len(primary) == 62 and primary < fresh


def design(high):
    opened = fresh
    if high:
        from highplane import extra

        opened = opened | extra
    A = opened - primary
    counts = np.array([sum(z == j // 8 * 8 for r, z in A) for j in range(512)])
    counts[208:224] *= 2
    return opened, counts


def quadratic(x, counts):
    v = freq(x)
    b = group(v).transpose(2, 0, 3, 1)[::2].reshape(16, 48, 512)
    h = basis()
    a = group(np.fft.fft(h / TWIST))[::2]
    c = np.random.default_rng(403).normal(size=(12, 128))
    cc = group(freq(c)).transpose(1, 0, 2)[::2].reshape(16, 48) / np.sqrt(128)
    y = np.fft.fft(np.einsum("ijf,if->jf", v, freq(c))) / TWIST / 128
    Q = []
    T = []
    for i in range(int(counts.max()) + 1):
        f = b[:, :, counts == i]
        c = f.conj() @ f.swapaxes(1, 2) * GROUP / 1e6
        t = (a[:, None, :] * f.reshape(16, 12, 4, -1).sum(-1)).reshape(16, 48)
        t /= np.sqrt(128 * 512 * 1e6 * 2)
        raw = y[counts == i]
        assert abs((t * cc).sum() - (raw @ h).sum() / np.sqrt(512 * 1e6 * 2)) < 1e-8
        assert (
            abs(
                2 * np.einsum("gi,gij,gj->", cc.conj(), c, cc).real
                - (abs(raw) ** 2 * WEIGHT).sum() / 1e6
            )
            < 1e-7
        )
        Q.append(c)
        T.append(t.conj())
    E = (x * x).sum((1, 2)) * 1.75 / 1e6
    return np.array(Q), np.array(T), np.diag(np.repeat(E, 4))


def load(dir, opened, counts):
    x = np.zeros((6144, 128))
    x[:5904] = np.fromfile(dir / "L3_n0_input.i8", dtype=np.int8).reshape(-1, 128)
    for row, j in opened:
        x[512 * row + j : 512 * row + j + 8] = MEAN
    v = quadratic(x.reshape(12, 512, 128), counts)
    x[3312:5712] = MEAN
    w = quadratic(x.reshape(12, 512, 128), counts)
    return v, w, counts


def price(data, rare, i, high, marks):
    t, g, n = grade(i, high)
    t = float(t)
    g = float(g)
    q = 20 if rare else 23
    counts = data[2]
    w = np.arange(int(counts.max()) + 1) * 2 * t * 21.25 * 3844 / 1e6
    W = 1 / (1 - w)
    z = 1 / np.sqrt(1 + float(mu) * np.mean(W[counts] - 1))

    def pair(a):
        M, T, E = a
        return sum(x * y for x, y in zip(W, M, strict=True)) - E, z * sum(
            x * y for x, y in zip(W, T, strict=True)
        )

    B, K = pair(data[0])
    C, V = pair(data[1])
    U = np.outer(u, u)
    C[0] += U
    vals = []
    for v in [(C, V), (2 * B - C, K, V)]:
        H, b = charge(residual(v, rare, q), marks, t, g, n)
        b = np.maximum(
            b, [1 + g / (1 - g) * sum(u[4 * r].real ** 2 for r in m) for m in marks]
        )
        vals.append((max(H), max(b)))
    return np.array(vals).ravel()


def collect(runs, all_high=False):
    opened, counts = design(all_high)
    lines = {}
    n = 0
    for f in sorted(runs.iterdir()):
        if f.name.startswith("zero") or not (f / "L3_n0_input.i8").exists():
            continue
        n += 1
        data = load(f, opened, counts)
        for r in (1, 0):
            for h in (0, 1):
                for i in range(1, 9 if h else 11):
                    k = grade(i, h)[2]
                    marks = list(combinations(range(6, 12), k))
                    vals = price(data, r, i, h, marks)
                    lines[r, h, i] = np.maximum(lines.get((r, h, i), np.zeros(4)), vals)
    assert n == 63
    for k, v in lines.items():
        print(*k, *[math.ceil(y * 1000) for y in v], flush=True)


if __name__ == "__main__":
    assert len(sys.argv) == 2 or (len(sys.argv) == 3 and sys.argv[2] == "--high")
    collect(Path(sys.argv[1]), len(sys.argv) == 3)
