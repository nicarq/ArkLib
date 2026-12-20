"""Sample raw L2 proposals and opening points at one prefix; compare true moments with certificate inputs.

    python sim2.py DATADIR SAMPLES NAME...     (run in the directory holding NAME.source)

Floating point and sampling: every number printed is a MEASUREMENT, not a certificate.
* The mask law is the colex law of columnlaw/roots/sim.py.
* The opening is drawn exactly from the uniform law on s_0 + rowspace of block b
  (excess/argument.md: E_P is uniform up to 2^-124 and E is an F_q-affine function of E_P),
  using the witness rows recorded in NAME.basis. Constant blocks are exact.
* Per pair the low proxy X, the first and second middle harmonics A and B, and the
  middle remainder R' are formed as in directl3/argument.md.
Outputs per prefix:
  truth     mean over columns of the sampled raw excess E (C(E_j)/U - a_j)_+, ppm
  ideal4    mean over columns of the buffered debit at the sampled mean with the sampled
            fourth central norm as width (variance 0): what a fourth-moment certificate
            with exact moments would charge, ppm
  moments   medians over pairs of sampled and certified quantities.
"""
import json
import sys
from pathlib import Path

import numpy as np

ARCHIVE = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(Path(__file__).resolve().parent), str(ARCHIVE/"columnlaw/roots")]
from sim import supports  # noqa: E402
from price import LEVELS, UNIT, allowance, debit  # noqa: E402

Q = 4294967197
n, blocks = 128, 30
K = np.arange(n)
IDX = (K[:, None]-K[None, :]) % n
SIGN = np.where(K[:, None] < K[None, :], -1, 1).astype(np.float32)
W = np.tile(np.where(np.arange(n) % 4 == 0, 1, 2), 2).astype(np.float64)
PRICE = np.array(LEVELS, dtype=np.float64)/UNIT
ALLOW = np.array([allowance(j) for j in range(512)], dtype=np.float64)/UNIT


def middle_square(z):
    x = ((z+8) % 16)-8
    c = (z-x)//16
    y = ((c+8) % 16)-8
    return y*y


def harmonics():
    """h_k(z) = 2 Re(ghat_p(k) e^{i pi k z/128}) for k=1,2 on the parity-p grid; tables over z mod 256."""
    w = np.arange(256)
    g = middle_square(w)-21.5
    tab = {}
    for k in (1, 2):
        h = np.zeros(256)
        for p in (0, 1):
            pts = w[w % 2 == p]
            coef = (g[pts]*np.exp(-1j*np.pi*k*pts/128)).sum()/128
            sel = w % 2 == p
            h[sel] = 2*np.real(coef*np.exp(1j*np.pi*k*w[sel]/128))
        tab[k] = h
    return tab


HARM = harmonics()


def pair_stats(src, C, batch=16):
    """Per (sample, pair): low, middle, high energies and X, A, B, R'."""
    m = C.shape[0]
    out = {k: np.zeros((m, 512)) for k in ("low", "mid", "high", "X", "A", "B", "Rp")}
    for start in range(0, 512, batch):
        R = np.arange(start, start+batch)
        cells = src[:, np.stack([R, R+512], axis=1), :].astype(np.float32)
        A = cells[..., IDX]*SIGN
        A = A.transpose(1, 2, 3, 0, 4).reshape(batch*2*n, blocks*n)
        z = np.rint(C@A.T).astype(np.int64).reshape(m, batch, 2*n)
        x = ((z+8) % 16)-8
        c = (z-x)//16
        y = ((c+8) % 16)-8
        hi = (c-y)//16
        zm = z % 256
        sl = slice(start, start+batch)
        out["low"][:, sl] = (x*x*W).sum(axis=2)
        out["mid"][:, sl] = (y*y*W).sum(axis=2)
        out["high"][:, sl] = (hi*hi*W).sum(axis=2)
        out["X"][:, sl] = ((x*x-22+(z & 1))*W).sum(axis=2)
        a = (HARM[1][zm]*W).sum(axis=2)
        b = (HARM[2][zm]*W).sum(axis=2)
        out["A"][:, sl] = a
        out["B"][:, sl] = b
        out["Rp"][:, sl] = out["mid"][:, sl]-9632-a-b
    return out


def transformed(row, k):
    """Coefficients of e_k * row in Z[X]/(X^128+1), e_k = X^{16k}+X^{-16k}, k>0."""
    if k == 0:
        return row.copy()
    out = np.zeros(n, dtype=np.int64)
    for j in range(n):
        for x in (j-16*k, j+16*k):
            v = row[x % n]
            out[j] += -v if (x < 0 or x >= n) else v
    return out


def balanced_digits(r):
    """Eight balanced base-16 digits of the canonical representative of residues r (int64 arrays)."""
    m7 = 7*((16**8-1)//15)
    x = np.where(r > m7, r-Q, r)
    ds = []
    for _ in range(8):
        a = (x+8) % 16-8
        ds.append(a)
        x = (x-a)//16
    assert (x == 0).all()
    return ds


def opening(name, rng, samples):
    """Exact samples of the 240 opening digit-cell energies under the uniform rowspace law."""
    raw = np.fromfile(name+".source", dtype=np.int8).reshape(30, 1024, n).astype(np.int64)
    weight = np.where(np.arange(n) % 4 == 0, 1, 2).astype(np.float64)
    out = np.zeros((samples, 240))
    for b, line in enumerate(Path(name+".basis").read_text().splitlines()):
        mask, *labels = line.split()
        s0 = raw[b, 0]
        if not labels:
            ds = balanced_digits(s0 % Q)
            for j in range(8):
                out[:, 8*b+j] = (weight*ds[j]**2).sum()
            continue
        rows = []
        for v in map(int, labels):
            h, k = divmod(v, 4)
            rows.append((transformed(raw[b, h], k)-transformed(s0, k)) % Q)
        rows = np.array(rows, dtype=object)
        coef = rng.integers(0, Q, size=(samples, len(rows)))
        E = np.zeros((samples, n), dtype=object)
        for t in range(len(rows)):
            E = E+coef[:, t:t+1].astype(object)*rows[t][None, :]
        E = (E+s0[None, :]) % Q
        E = E.astype(np.int64)
        ds = balanced_digits(E)
        for j in range(8):
            out[:, 8*b+j] = (weight*ds[j]**2).sum(axis=1)
    return out


def images(name):
    if Path(name+".images").exists():
        cells = np.array([int(x) for x in Path(name+".images").read_text().splitlines()])
    else:
        data = np.fromfile(name+".bin", dtype=np.int8).astype(np.int64).reshape(-1, 128)
        cells = (data**2).sum(axis=1)[3312:5712]
    return np.array([cells[(j-3312) % 512::512].sum() for j in range(512)], dtype=np.float64)


def report(datadir, name, samples):
    rng = np.random.default_rng(20261219)
    src = np.fromfile(name+".source", dtype=np.int8).reshape(blocks, 1024, n)
    C = supports(rng, samples)
    st = pair_stats(src, C)
    op = opening(name, rng, samples)
    j = np.arange(512)
    E = (st["low"][:, 171*j % 512]+st["mid"][:, 171*(j-1) % 512]+st["high"][:, 171*(j-2) % 512]
         + np.concatenate([op, np.zeros((samples, 272))], axis=1)+224.0*((j >= 80) & (j < 272))+images(name))
    grid = np.minimum(len(PRICE)-1, np.ceil(E/50).astype(np.int64))
    truth = np.maximum(0, PRICE[grid]-ALLOW).mean()*1e6
    mu = E.mean(axis=0)
    w4 = ((E-mu)**4).mean(axis=0)**.25
    ideal = sum(debit(int(np.ceil(mu[c])), allowance(c), int(np.ceil(w4[c])), 0, 0) for c in range(512))/(512*UNIT)*1e6
    cert = {c["j"]: c for c in json.loads((Path(datadir)/(name+".json")).read_text())}

    def med(x):
        return float(np.median(x))
    X, A, B, Rp = st["X"], st["A"], st["B"], st["Rp"]
    muA = A.mean(axis=0)
    rows = {
        "X 4th root": med((X**4).mean(0)**.25),
        "A 4th root raw": med((A**4).mean(0)**.25),
        "A 4th root centred": med(((A-muA)**4).mean(0)**.25),
        "mean A": med(muA), "min mean A": float(muA.min()), "max mean A": float(muA.max()),
        "X+A 4th root raw": med(((X+A)**4).mean(0)**.25),
        "X+A-EA 4th root": med(((X+A-muA)**4).mean(0)**.25),
        "B 4th root": med((B**4).mean(0)**.25),
        "E R'^2": med((Rp**2).mean(0)), "E (B+R')^2": med(((B+Rp)**2).mean(0)),
        "max |R'|": float(np.abs(Rp).max()),
        "column sd": med(E.std(axis=0)), "column 4th central root": med(w4),
    }
    bound = {
        "w (cert, X+A+Z+D)": med([c["w"] for c in cert.values()]),
        "lm_fourth root": med([c["lm_fourth"]**.25 for c in cert.values()]),
        "v (cert, E R^2)": med([c["v"] for c in cert.values()]),
    }
    print(f"{name} samples {samples} truth_ppm {truth:.2f} ideal4_ppm {ideal:.1f} column_mean_max {mu.max():.0f}")
    print("  measured:", ", ".join(f"{k} {v:.0f}" for k, v in rows.items()))
    print("  certified:", ", ".join(f"{k} {v:.0f}" for k, v in bound.items()), flush=True)
    np.save(f"{datadir}/{name}.mu.npy", np.stack([mu, w4, muA[171*(j-1) % 512]]))


if __name__ == "__main__":
    datadir, count = sys.argv[1], int(sys.argv[2])
    for name in sys.argv[3:]:
        report(datadir, name, count)
