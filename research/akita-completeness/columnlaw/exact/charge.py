"""One-column charge with the exact first-harmonic mean, the uncapped opening and the modulo-4
and modulo-8 low-digit fourth moments.

    python -B charge.py --saved --ideal [NAME...] > table.tsv
    python -B charge.py STAGED [NAME...]     (STAGED holds roots3/, fix/, stage13/, sparse/data)

Per column the charge is min(present, threshold-free, new). `present` and `threshold-free` are
columnlaw/sparse/cert.py. `new` is the smallest buffered debit (columnlaw/sparse/price.py) over:

  harmonic route (harmonics/argument.md, directl3/argument.md), for each shift
      s in {gamma f / 8 : f = 0..8}, gamma the certified bound of harmonic_mean.py for the
      middle pair 171 (j - 1): B = A + s with the archive's shift inequalities, joined to the low
      proxy X by the archive's mixed bound; centre lowered by s; second harmonic split or not;
      at s = 0 also the archived pair (lm_var, lm_fourth) of score/cubic.py fourth_joint, which
      keeps the archive's triple-distance cubic term and its own low fourth moment;
  raw-middle route (powers/argument.md, choice "joint"): centre joint_u, no remainder, fourth
      norm of low proxy + raw middle proxy + raw high proxy.

Both use q_X = the smallest of the archive low_fourth, lowfourth.low_fourth_mod4 when
mod4/NAME.mod4 exists, lowfourth8.low_fourth_mod8 when mod8/NAME.mod8 has the pair, and
lowfourth8.low_fourth_zero_cell when mod8/NAME.cell has the pair; the script then checks in
NAME.source that cell r + 512 is all zero.
For j < 240 the opening tuple (c, e1, m2, m3, m4) of opening.py replaces the archived centre, and
    E (U + D)^4 <= u^4 + 4 u^3 e1 + 6 v m2 + 4 m0 m3 + m4
with u, v, m0 bounds on the fourth norm, the second moment and |E U| of the proposal part U,
which is independent of the point before selection. On the raw-middle route m0 is the archive's
low mean bound (the raw proxies have mean zero). On the harmonic route U = X + A + s + Z and
-E A lies in [gamma, gamma_up], so m0 = min(sqrt(v), low mean bound + max(gamma_up - s, s - gamma)).
gamma_up = ceil(1.0004 (gamma + 1)) is valid because harmonic_mean.py floors
(-alpha - |alpha'| - 1e-6)(1 - 1e-9) S with S the computed sum, the true sum is at most
(1 + 1e-11) S, -E A <= (-alpha + |alpha'|) S, and (26.10827 / 26.10039) < 1.00031.
With --ideal the script also prints the charge when q_X is replaced by 3 (420 W2)^2: this
column is a hypothetical substitution. It can underestimate even the true fourth moment.
"""
import argparse
import importlib.util
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
A = HERE.parents[1]
sys.path[:0] = [str(HERE), str(A/"columnlaw/sparse"), str(A/"harmonics"), str(A/"powers")]
from fixtures import DIRS, inputs  # noqa: E402
from price import N, UNIT, allowance, debit, ppm  # noqa: E402
from joint import W2, errors, harmonic, low_fourth, root4, up_sqrt  # noqa: E402
from lowfourth import low_fourth_mod4  # noqa: E402
from lowfourth8 import low_fourth_mod8, low_fourth_zero_cell  # noqa: E402


def _load(label, path):
    spec = importlib.util.spec_from_file_location(label, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


_sparse = _load("sparse_cert", A/"columnlaw/sparse/cert.py")
general, present, second_width = _sparse.general, _sparse.present, _sparse.second_width

GAMMA = {line.split("\t")[0]: [int(x) for x in line.split("\t")[1].split()]
         for line in (HERE/"gamma.tsv").read_text().splitlines()[1:]}
IDEAL = 3*(420*W2)**2
TOP31_ZERO = {"zero_s0"}     # columnlaw/roots/README.md: charge 0 by the deterministic top-31 bound


def mixed(low, qx, row, saving, s):
    """harmonics/joint.py `mixed` with the low fourth moment passed in."""
    vx = low[3]
    vh, qh = harmonic(row)
    qh += s**4-4*s**3*saving+6*s*s*vh-4*s*844000*saving
    vh += s*s-2*s*saving
    if min(vh, qh) < 0:
        return None
    cross, err, third = errors(row, s)
    v = min((up_sqrt(vx)+up_sqrt(vh))**2, vx+vh+2*cross)
    b = min(420*W2*vh+err, up_sqrt(qx*qh))
    q = qx+qh+6*b+4*up_sqrt(qx*b)+4*min(third, up_sqrt(qh*b))
    return v, q


def with_point(u, v, m0, op, old_n):
    """Fourth moment of U + D. op is the opening tuple, or None for the archived (n) form."""
    if op is None:
        if not old_n:
            return u**4
        return u**4+-(-4*u**3//1000)+6*v*old_n+8*m0*old_n*up_sqrt(old_n)+4*old_n*old_n
    _, e1, m2, m3, m4 = op
    return u**4+4*u**3*e1+6*v*m2+4*m0*m3+m4


def new_charge(c, gamma, op, qx):
    j = c["j"]
    base = allowance(j)
    par_ok = c["parity"] >= 500
    p, t, mn = c["second"]
    wb = second_width(p, t, mn)
    centre_shift = (op[0]-c["opening_c"]) if op is not None else 0
    old_n = c["opening_n"] if op is None else 0
    best = None
    low = [0]+c["low"]
    row = [0]+c["harm"]
    gamma_up = -(-10004*(gamma+1)//10000)
    offers = [(0, (c["lm_var"], c["lm_fourth"]))]      # score/cubic.py fourth_joint, with its cubic term
    offers += [(s, mixed(low, qx, row, gamma, s)) for s in sorted({gamma*f//8 for f in range(9)})]
    for s, r in offers:
        if r is None:
            continue
        vz, qz = r
        u = root4(qz)+c["high_root"]
        v = (up_sqrt(vz)+up_sqrt(c["high_var"]))**2
        m0 = min(up_sqrt(vz), low[4]+max(gamma_up-s, s-gamma))
        width = root4(with_point(u, v, m0, op, old_n))+(19 if par_ok else 0)
        centre = c["u"]+centre_shift+c["images"]-(224 if par_ok else 0)-s
        d = min(debit(centre, base, width+wb, c["v"]-18903, 4710), debit(centre, base, width, c["v"], 7520))
        best = d if best is None else min(best, d)
    m, vm, middle = c["raw_mid"]
    u = c["high_root"]+middle+root4(qx)
    v = (up_sqrt(c["high_var"])+up_sqrt(vm)+up_sqrt(low[3]))**2
    width = root4(with_point(u, v, low[4], op, old_n))
    d = debit(c["joint_u"]+centre_shift+c["images"], base, width, 0, 0)
    return d if best is None else min(best, d)


def evaluate(staged, name, ideal):
    cols, ops, empty = inputs(staged, name)
    assert len(GAMMA[name]) == 512 and min(GAMMA[name]) >= 0
    mod4_path = HERE/"mod4"/(name+".mod4")
    mod4 = mod4_path.read_text().splitlines() if mod4_path.exists() else None
    mod8_path = HERE/"mod8"/(name+".mod8")
    mod8 = {int(s.split()[0]): s for s in mod8_path.read_text().splitlines()} if mod8_path.exists() else {}
    cell_path = HERE/"mod8"/(name+".cell")
    cell = {int(s.split()[0]): s for s in cell_path.read_text().splitlines()} if cell_path.exists() else {}
    assert sorted(cell) == sorted(empty)
    tot = dict(present=0, general=0, new=0, combined=0, ideal=0)
    fails = 0
    for c in cols:
        j = c["j"]
        i = 171*j % 512
        par = [i] + c["par"]
        qx = low_fourth(par)
        if mod4:
            qx = min(qx, low_fourth_mod4(mod4[i], par))
        if i in mod8:
            qx = min(qx, low_fourth_mod8(mod8[i], par))
        if i in cell:
            qx = min(qx, low_fourth_zero_cell(cell[i]))
        gamma = GAMMA[name][171*(j-1) % 512]
        op = ops[j] if j < 240 else None
        pr, ok = present(c)
        fails += not ok
        ge = general(c)
        nw = min(new_charge(c, gamma, op, qx), new_charge(c, gamma, None, qx) if j < 240 else 1 << 62)
        tot["present"] += pr
        tot["general"] += ge
        tot["new"] += nw
        tot["combined"] += min(pr, ge, nw)
        if ideal:
            idl = min(new_charge(c, gamma, op, min(qx, IDEAL)), nw)
            tot["ideal"] += min(pr, ge, idl)
    if name in TOP31_ZERO:
        assert all(c["images"] == 0 for c in cols)
        tot["combined"] = 0
    below = tot["combined"] * 10**6 <= 1492 * N * UNIT
    return fails, {k: ppm(v) for k, v in tot.items()}, bool(mod4), below


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    parser = argparse.ArgumentParser(description="Replay L3 column charges from staged or saved inputs.")
    parser.add_argument("--saved", action="store_true", help="Use the packaged inputs instead of STAGED")
    parser.add_argument("--ideal", action="store_true", help="Include the hypothetical low moment")
    parser.add_argument("paths", nargs="*", metavar="[STAGED] [NAME ...]")
    args = parser.parse_intermixed_args()
    if not args.saved and not args.paths:
        parser.error("Pass --saved or a staging directory.")
    staged = None if args.saved else Path(args.paths.pop(0))
    names = args.paths or sorted(DIRS)
    if set(names) - DIRS.keys():
        parser.error("Unknown history. See histories.txt.")
    ideal = args.ideal
    truth = {}
    for line in (A/"columnlaw/sparse/table.tsv").read_text().splitlines()[1:]:
        f = line.split("\t")
        truth[f[0]] = f[4] if len(f) > 4 and f[4] != "-" else ""
    print("history\tpresent_ppm\tfailed_columns\tthreshold_free_ppm\tnew_ppm\tcombined_ppm\tbelow_1492"
          "\tmod4_low\tsampled_truth_ppm"+("\tideal_low_ppm" if ideal else ""), flush=True)
    for name in names:
        fails, r, has, below = evaluate(staged, name, ideal)
        print(f"{name}\t{r['present']:.1f}\t{fails}\t{r['general']:.1f}\t{r['new']:.1f}\t{r['combined']:.1f}"
              f"\t{'yes' if below else 'no'}\t{'yes' if has else 'no'}\t{truth.get(name, '')}"
              + (f"\t{r['ideal']:.1f}" if ideal else ""), flush=True)
