"""Sampled opening moments against the certified tuples (MEASURED, not a certificate).

    python opening_check.py SAMPLES DIR:NAME...   (writes to stdout)

The sampler draws E = s0 + sum_t coef_t row_t mod q with uniform coef, as sparse/sim2.py
opening does, with the same generator calls. It is checked to reproduce sim2.opening exactly on
a short run, then used for a long run on the blocks with non-pivot coordinates and on block 0.
"""
import importlib.util
import os
import sys
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
SPARSE = HERE.parent / "sparse"


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


op = load("opening_cert", HERE/"opening.py")
sys.path[:0] = [str(SPARSE), str(SPARSE.parent/"roots")]
sim2 = None
Q, N = op.Q, op.N
CHUNK = 50000
W = np.array(op.WEIGHT, dtype=np.float64)


def fast_opening(name, rng, samples, keep):
    """Same law and generator calls as sim2.opening; energies only for blocks in keep."""
    raw = np.fromfile(name+".source", dtype=np.int8).reshape(30, 1024, N).astype(np.int64)
    out = np.full((samples, 240), np.nan)
    for b, line in enumerate(Path(name+".basis").read_text().splitlines()):
        mask, *labels = line.split()
        s0 = raw[b, 0]
        if not labels:
            ds = sim2.balanced_digits(s0 % Q)
            for j in range(8):
                out[:, 8*b+j] = (W*ds[j]**2).sum()
            continue
        rows = np.array([(sim2.transformed(raw[b, h], k)-sim2.transformed(s0, k)) % Q
                         for h, k in (divmod(int(v), 4) for v in labels)], dtype=np.uint64)
        coef = rng.integers(0, Q, size=(samples, len(rows))).astype(np.uint64)
        if b not in keep:
            continue
        lo, hi = coef & np.uint64(0xFFFF), coef >> np.uint64(16)
        q = np.uint64(Q)
        E = ((((hi @ rows) % q) << np.uint64(16)) % q+(lo @ rows) % q+(s0 % Q).astype(np.uint64)) % q
        ds = sim2.balanced_digits(E.astype(np.int64))
        for j in range(8):
            out[:, 8*b+j] = (W*ds[j]**2).sum(axis=1)
    return out


def check(d, name, samples):
    global sim2
    os.chdir(d)
    sim2 = sim2 or load("sim2", SPARSE/"sim2.py")
    keep_all = set(range(30))
    a = sim2.opening(name, np.random.default_rng(7), 64)
    b = fast_opening(name, np.random.default_rng(7), 64, keep_all)
    assert np.array_equal(a, b), "fast sampler differs from sim2.opening"
    lines = Path(name+".basis").read_text().splitlines()
    rblocks = [b for b, line in enumerate(lines) if "R" in line.split()[0]]
    dense = next(b for b, line in enumerate(lines) if "P" in line.split()[0] and "R" not in line.split()[0])
    keep = set(rblocks) | {dense}
    chosen = op.opening(".", name)
    alt = op.alternatives(".", name)
    cols = [j for blk in sorted(keep) for j in range(8*blk, 8*blk+8)]
    centre = np.array([chosen[j][0] for j in cols], dtype=np.float64)
    sums = np.zeros((8, len(cols)))
    rng = np.random.default_rng(20261219)
    for start in range(0, samples, CHUNK):
        D = fast_opening(name, rng, min(CHUNK, samples-start), keep)[:, cols]-centre
        sums += np.stack([(D**k).sum(axis=0) for k in range(1, 9)])
    moments = dict(zip(cols, (sums/samples).T))
    print(f"{name}: sim2.opening reproduced on 64 draws; {samples} draws; blocks with R {rblocks}, "
          f"no-R block {dense}")
    print("  col  c_new  meanD  e1 | E D^2    m2  ratio   z | E D^3  m3  ratio | E D^4  m4  ratio   z | old m2  old m4")
    worst2 = worst4 = 0
    zmax = -np.inf
    for blk in sorted(keep):
        for j in range(8*blk, 8*blk+8):
            c, e1, m2, m3, m4 = chosen[j]
            assert chosen[j] == alt[j][0]
            mom = moments[j]
            worst2, worst4 = max(worst2, mom[1]/m2), max(worst4, mom[3]/m4)
            z2 = (mom[1]-m2)/np.sqrt((mom[3]-mom[1]**2)/samples)
            z4 = (mom[3]-m4)/np.sqrt((mom[7]-mom[3]**2)/samples)
            zmax = max(zmax, z2, z4)
            print(f"  {j:3d} {c:6d} {mom[0]:6.1f} {e1:3d} | {mom[1]:9.0f} {m2:9d} {mom[1]/m2:.3f} {z2:+5.1f} | "
                  f"{mom[2]:11.4g} {m3:11.4g} {mom[2]/m3:+.3f} | {mom[3]:11.4g} {m4:11.4g} {mom[3]/m4:.3f} {z4:+5.1f} | "
                  f"{alt[j][1][2]:7d} {alt[j][1][4]:11.4g}")
    print(f"  worst measured/certified: m2 {worst2:.3f}, m4 {worst4:.3f}; largest z (sampling standard errors "
          f"above the bound) {zmax:+.1f}", flush=True)




def pair_table(draws):
    """Sampled E d_j(y)^2 d_j(lam y)^2 against the exact sums of opening_pairs.tsv (sim2.balanced_digits)."""
    rng = np.random.default_rng(3)
    y = rng.integers(0, Q, size=draws).astype(np.uint64)
    dy = sim2.balanced_digits(y.astype(np.int64))
    worst = 0
    for lam, sums in sorted(op.pairs().items()):
        dz = sim2.balanced_digits(((y*np.uint64(lam)) % np.uint64(Q)).astype(np.int64))
        for j in range(8):
            x = (dy[j]**2*dz[j]**2).astype(np.float64)
            worst = max(worst, abs(x.mean()-sums[j]/Q)/(x.std()/np.sqrt(draws)))
    print(f"opening_pairs.tsv: {len(op.pairs())} multipliers x 8 planes against {draws} sampled y, "
          f"largest |z| {worst:.1f}", flush=True)


def rank(vectors):
    rows = [list(v) for v in vectors]
    r = 0
    for col in range(len(rows[0])):
        piv = next((t for t in range(r, len(rows)) if rows[t][col]), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv = pow(rows[r][col], Q-2, Q)
        for t in range(len(rows)):
            if t != r and rows[t][col]:
                f = rows[t][col]*inv % Q
                rows[t] = [(a-f*b) % Q for a, b in zip(rows[t], rows[r])]
        r += 1
    return r


def brute(d, name, limit):
    """Recount coplanar triples and circuits by direct rank computation (all sets, or `limit` random 4-sets)."""
    from itertools import combinations
    for b, block, mask, labels in op.read(d, name):
        if "R" not in mask:
            continue
        cl = op.classes(op.forms(block, mask, labels), block[0])
        reps = [[int(x) for x in k] for k, _ in cl]
        planes, circuits = op.structure([k for k, _ in cl])
        triples = {t for p in planes for t in combinations(p, 3)}
        n = len(reps)
        coplanar = {t for t in combinations(range(n), 3) if rank([reps[i] for i in t]) == 2}
        assert coplanar == triples, (name, b)
        circ = set(circuits)
        assert len(circ) == len(circuits)
        quads = list(combinations(range(n), 4))
        if len(quads) > limit:
            rng = np.random.default_rng(b)
            quads = [quads[i] for i in rng.choice(len(quads), limit, replace=False)] + sorted(circ)
        bad = 0
        for t in quads:
            is_circuit = rank([reps[i] for i in t]) == 3 and not any(s in coplanar for s in combinations(t, 3))
            bad += is_circuit != (t in circ)
        assert bad == 0, (name, b, bad)
        print(f"{name} block {b}: {n} classes, {len(coplanar)} coplanar triples and the circuit flag of "
              f"{len(quads)} 4-sets agree with direct ranks", flush=True)


if __name__ == "__main__":
    samples = int(sys.argv[1])
    for item in sys.argv[2:]:
        d, name = item.split(":")
        check(d, name, samples)
    pair_table(2000000)
    for item in sys.argv[2:]:
        d, name = item.split(":")
        brute(d, name, 200000)
