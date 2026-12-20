"""Sample raw L2 proposals at a built prefix and measure every L3 column.

Run in the WORK directory of run.sh with numpy: python sim.py SAMPLES NAME...
Floating point and sampling: a measurement, not a certificate.

The mask law and digit split follow columnlaw/fluctuation.py, for all 512
pairs instead of two. Column j takes the low digit of pair 171j, the middle
digit of pair 171(j-1) and the high digit of pair 171(j-2), mod 512.
The empirical charge prices E_j = low+middle+high+opening+binary+images with
the directl3 price table and allowance a_j, without the pass indicator, so it
estimates the raw expected excess that D_2 must bound at this one history.
Two opening models are priced. "cap" is the archive's earlier charge c_j
(residue/condition.py), which charges every non-pivot coordinate (label R) the
maximum digit square 64. "sampled" keeps constant coordinates exact and draws
an independent uniform digit in [-8,7] for every coordinate labelled P or R.
Such a coordinate is a nonconstant function of the fresh point, so "sampled"
models the actual opening and "cap" is an upper bound.
"""
from pathlib import Path
import sys
import numpy as np

ARCHIVE = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ARCHIVE/"directl3"), str(ARCHIVE/"score"), str(ARCHIVE/"residue")]
from marginal import LEVELS, UNIT, allowance  # noqa: E402
from cubic import digest, opening_inputs  # noqa: E402
from condition import balanced  # noqa: E402

n, blocks = 128, 30
TAB = None
W = np.tile(np.where(np.arange(n) % 4 == 0, 1, 2), 2).astype(np.float64)
K = np.arange(n)
IDX = (K[:, None]-K[None, :]) % n
SIGN = np.where(K[:, None] < K[None, :], -1, 1).astype(np.float32)
PRICE = np.array(LEVELS, dtype=np.float64)/UNIT
ALLOW = np.array([allowance(j) for j in range(512)], dtype=np.float64)/UNIT


def supports(rng, m):
    from math import comb
    global TAB
    if TAB is None:
        TAB = np.array([[float(comb(c, i)) for i in range(32)] for c in range(n)])
    out = np.zeros((m, blocks, n), dtype=np.float32)
    for b in range(blocks):
        need = np.arange(m)
        while len(need):
            pos = np.sort(np.argsort(rng.random((len(need), n)), axis=1)[:, :31], axis=1)
            ok = TAB[pos, np.arange(1, 32)[None, :]].sum(axis=1) < 2.0**98
            sg = rng.choice(np.array([-1, 1], dtype=np.float32), size=(int(ok.sum()), 31))
            out[need[ok][:, None], b, pos[ok]] = sg
            need = need[~ok]
    return out.reshape(m, blocks*n)


def digits(z):
    z = z.astype(np.int64)
    x = ((z+8) % 16)-8
    c = (z-x)//16
    y = ((c+8) % 16)-8
    return x, y, (c-y)//16


def energies(src, C, batch=32):
    m = C.shape[0]
    out = np.zeros((3, m, 512))
    over = 0
    for start in range(0, 512, batch):
        R = np.arange(start, start+batch)
        cells = src[:, np.stack([R, R+512], axis=1), :].astype(np.float32)
        A = cells[..., IDX]*SIGN
        A = A.transpose(1, 2, 3, 0, 4).reshape(batch*2*n, blocks*n)
        z = np.rint(C@A.T).reshape(m, batch, 2*n)
        over += int(((z < -2184) | (z > 1911)).any(axis=(1, 2)).sum())
        for plane, d in enumerate(digits(z)):
            out[plane][:, start:start+batch] = (d*d*W).sum(axis=2)
    return out, over


def sampled_opening(name, rng, samples):
    """Constant coordinates exact; labels P and R get independent uniform digits in [-8,7]."""
    raw = memoryview(Path(name+".source").read_bytes()).cast("b")
    weight = np.array([1 if i % 4 == 0 else 2 for i in range(128)], dtype=np.float64)
    out = np.zeros((samples, 240))
    for b, row in enumerate(Path(name+".basis").read_text().splitlines()):
        mask = row.split()[0]
        free = np.array([k in "PR" for k in mask])
        digits = np.array([list(balanced(x)) for x in raw[131072*b:131072*b+128]])
        for j in range(8):
            fixed = (weight*(~free)*digits[:, j]**2).sum()
            u = rng.integers(-8, 8, size=(samples, int(free.sum())))
            out[:, 8*b+j] = fixed+(u*u*weight[free]).sum(axis=1)
    return out


def fixed_terms(name, rng, samples):
    cells = np.array([int(x) for x in Path(name+".images").read_text().splitlines()])
    images = np.array([cells[(j-3312) % 512::512].sum() for j in range(512)], dtype=np.float64)
    cap = np.array([c for c, _ in opening_inputs(name, Path(name+".source").read_bytes(),
                                                 {"opening_basis": digest(name+".basis")})])
    binary = np.array([224.0*(80 <= j < 272) for j in range(512)])
    extra = {"cap": binary+np.concatenate([cap, np.zeros(272)])}
    extra["sampled"] = binary+np.concatenate([sampled_opening(name, rng, samples),
                                              np.zeros((samples, 272))], axis=1)
    return images, extra


def report(name, samples):
    rng = np.random.default_rng(20261219)
    src = np.fromfile(name+".source", dtype=np.int8).reshape(blocks, 1024, n)
    C = supports(rng, samples)
    (low, mid, high), over = energies(src, C)
    j = np.arange(512)
    col = [low[:, 171*j % 512], mid[:, 171*(j-1) % 512], high[:, 171*(j-2) % 512]]
    images, extra = fixed_terms(name, rng, samples)
    print(f"{name} samples {samples} L2 overflow fraction {over/samples:.4f}")
    for label, x in zip(("low", "middle", "high"), col):
        means = x.mean(axis=0)
        print(f"  {label:6s} column mean: average {means.mean():8.1f} max {means.max():8.1f} | "
              f"sd average {x.std(axis=0).mean():6.1f} | sample max {x.max():8.0f}")
    lmh = col[0]+col[1]+col[2]
    print(f"  low+middle+high mean {lmh.mean():8.1f} column max mean {lmh.mean(axis=0).max():8.1f} "
          f"sample max {lmh.max():8.0f}")
    for label, fixed in extra.items():
        total = lmh+fixed+images
        grid = np.minimum(len(PRICE)-1, np.ceil(total/50).astype(np.int64))
        excess = np.maximum(0, PRICE[grid]-ALLOW)
        print(f"  opening {label:7s} E_j mean {total.mean():8.1f} column max mean "
              f"{total.mean(axis=0).max():8.1f} sample max {total.max():8.0f} | raw excess "
              f"(C(E_j)/U-a_j)_+ mean {excess.mean()*1e6:8.1f} ppm, worst column "
              f"{excess.mean(axis=0).max()*1e6:9.1f} ppm | mean_j C(E_j)/U {PRICE[grid].mean():.4f}")


if __name__ == "__main__":
    count = int(sys.argv[1])
    for name in sys.argv[2:]:
        report(name, count)
