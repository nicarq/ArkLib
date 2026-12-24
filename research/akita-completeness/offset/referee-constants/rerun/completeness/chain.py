#!/usr/bin/env python3
"""Proved constants of completeness.md, in exact rationals with outward-rounded exponentials.

Usage: python3 -I chain.py > chain.log
Imports offset/budget/budget.py (read only) for digit laws, colex cylinders, exact exp/cosh
enclosures and the orbit.md encoding charge. Caps and byte counts come from the pinned planner
runs in planner/*.tsv.
"""
import math
import re
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "budget"))
import budget as b  # noqa: E402

N_TRY = 4096
Q = b.Q
W1, W2 = b.W1, b.W2
PAYLOAD_SQ = 49152**2

CONFIGS = [
    ("published", "published_recheck.tsv"),
    ("L4x1.02 L5x2", "L4x1.02_L5x2.tsv"),
    ("L4x1.02 L5x2.23", "L4x1.02_L5x2.23.tsv"),
    ("L4x1.02 L5x3", "L4x1.02_L5x3.tsv"),
    ("L4x1.02 L5x4", "L4x1.02_L5x4.tsv"),
    ("L4x1.02 L5x2 Tx1.1", "L4x1.02_L5x2_Tx1.1.tsv"),
    ("L4x1.02 L5x2 Tx1.2", "L4x1.02_L5x2_Tx1.2.tsv"),
    ("L4x1.02 L5x2 Tx1.3", "L4x1.02_L5x2_Tx1.3.tsv"),
    ("L4x1.02 L5x2 Tx1.4", "L4x1.02_L5x2_Tx1.4.tsv"),
    ("L4x1.02 L5x2 Tx1.5", "L4x1.02_L5x2_Tx1.5.tsv"),
    ("L4x1.02 L5x2 Tx2", "L4x1.02_L5x2_Tx2.tsv"),
    ("L4x1.02 L5x4 Tx1.1", "L4x1.02_L5x4_Tx1.1.tsv"),
    ("L4x1.02 L5x4 Tx1.3", "L4x1.02_L5x4_Tx1.3.tsv"),
    ("L4x1.02 L5x4 Tx1.4", "L4x1.02_L5x4_Tx1.4.tsv"),
    ("L4x1.02 L5x4 Tx1.5", "L4x1.02_L5x4_Tx1.5.tsv"),
    ("L4x1.02 L5x4 Tx2", "L4x1.02_L5x4_Tx2.tsv"),
]
CHOSEN = "L4x1.02 L5x4 Tx1.3"


def up(x, grid=10**12):
    return F(math.ceil(F(x) * grid), grid)


def lg(x):
    x = F(x)
    return math.log2(x.numerator) - math.log2(x.denominator)


def planner(name):
    text = (HERE / "planner" / name).read_text()
    caps = [int(c) for c in re.findall(r"A_route=L2\(cap=(\d+)", text)]
    assert len(caps) == 3
    nbytes = int(re.search(r"^planner_estimate_bytes\t(\d+)", text, re.M).group(1))
    bits = dict(re.findall(r"^sis\t(recursive fold [34]|terminal) .*?bits=([\d.]+)", text, re.M))
    return {"L4": caps[0], "L5": caps[1], "T": caps[2]}, nbytes, bits


def chord_row_mgf(theta):
    """carry/argument.md L2 row moment: max over the colex mixture and the full shell."""
    c = b.cosh_hi(16 * theta)

    def one(n, k):
        p = min(F(1), F(56, n))
        return c ** (31 - k) * (1 + p * (c - 1)) ** k

    mix = sum(w * one(a, kk) for _, a, kk, w in b.CYL)
    return max(mix, one(128, 31))


def rho2(theta_up, theta_dn, offset=True):
    """L2 overflow of z+u, u uniform on [-136,119], 131,072 coordinates, 30 rows."""
    us = range(-136, 120) if offset else [0]
    up_avg = sum(b.exp_hi(theta_up * u) for u in us) / len(us)
    dn_avg = sum(b.exp_hi(-theta_dn * u) for u in us) / len(us)
    t_up = 131072 * b.exp_hi(-1912 * theta_up) * up_avg * chord_row_mgf(theta_up) ** 30
    t_dn = 131072 * b.exp_hi(-2185 * theta_dn) * dn_avg * chord_row_mgf(theta_dn) ** 30
    return t_up, t_dn


MODELS = ("same", "planes", "free")


def wsum(n, model):
    """Packed weight of n digit planes of 128 logical digits: 224 each under P1, at most 256 otherwise."""
    return n * (W1 if model in ("same", "planes") else 256)


def w2sum(n, model):
    return n * (W2 if model in ("same", "planes") else 512)


def w_shift(model):
    """max over shifts i of sum_j w_j pi_(j-i): rearrangement under P1, 2*31 otherwise."""
    if model == "free":
        return F(62)
    pis = sorted(b.PI, reverse=True)
    return max(2 * sum(pis[:96]) + sum(pis[96:]), b.WSTAR)


def field_mean_var(rings, base, depth, model):
    """Energy mean and variance of `rings` entries of uniform Z_q cells, `depth` digit planes each.

    same: the digit planes of one element share a logical position (P1 and P2; budget.field_seg).
    planes, free: the digits of one element may carry different weights, each at most 2.
    """
    if model == "same":
        return b.field_seg(rings, base, depth)
    _, _, laws = b.field_stats(base, depth)
    e2 = [F(sum(v * v * n for v, n in law.items()), sum(law.values())) for law in laws]
    e4 = [F(sum(v**4 * n for v, n in law.items()), sum(law.values())) for law in laws]
    sds = [b.sqrt_hi(m4 - m2 * m2) for m2, m4 in zip(e2, e4)]
    return wsum(rings * depth, model) * max(e2), rings * 128 * 4 * sum(sds) ** 2


def e3_bound(model):
    """E[E_3 1{A_2}] for every legal S_2; Lemma D2 with x = z (u + 8 uniform on [-128,128))."""
    e2_16, _ = b.uniform_digit(16)
    planes01 = wsum(2048, model) * e2_16
    pis = sorted(b.PI, reverse=True)
    ez2 = 30 * 256 * sum(pis[:56])
    plane2 = wsum(1024, model) * (ez2 / 65536 + F(1, 4))
    field = field_mean_var(330, 16, 8, model)[0]
    bits = F(wsum(192, model))
    return dict(planes01=planes01, ez2_max=ez2, plane2=plane2, field=field, bits=bits,
                total=planes01 + plane2 + field + bits)


def means(caps, e3, g8, g7, model):
    e2_32, _ = b.uniform_digit(32)
    e2_64, _ = b.uniform_digit(64)
    ws = w_shift(model)

    def fm(r, base, depth):
        return field_mean_var(r, base, depth, model)[0]

    m4 = {
        "low digits of z_3+u_3": wsum(512, model) * e2_32,
        "top digits of z_3+u_3": ws * e3 / 1024 + F(wsum(512, model), 4),
        "12 openings": fm(12, 32, 7),
        "96 images": fm(96, 32, 7),
        "192 binary": F(wsum(192, model)),
    }
    mu4 = sum(m4.values())
    y4 = min(F(caps["L4"]), 31 * mu4 + (1 - g8) * caps["L4"])
    m5 = {
        "low digits of z_4+u_4": wsum(256, model) * e2_64,
        "top digits of z_4+u_4": 2 * y4 / 4096 + F(wsum(256, model), 4),
        "8 openings": fm(8, 64, 6),
        "56 images": fm(56, 64, 6),
    }
    mu5 = sum(m5.values())
    y5 = min(F(caps["L5"]), 31 * mu5 + (1 - g7) * caps["L5"])
    fixed_t = wsum(128, model) * e2_64 + F(wsum(128, model), 4) + fm(7, 64, 6) + fm(56, 64, 6)
    mu_t = fixed_t + 2 * y5 / 4096
    return dict(m4=m4, mu4=mu4, ws=ws, y4=y4, m5=m5, mu5=mu5, y5=y5, mu_t=mu_t, fixed_t=fixed_t)


def t_variance(zeta, model):
    """Sum of the unit variances of E_T given z_5, for every z_5 with ||z_5||^2 <= zeta (Lemma 7.9)."""
    _, v2 = b.uniform_digit(64)
    sd_planes = (b.sqrt_hi(w2sum(128, model)) * (b.sqrt_hi(v2) + F(1, 2))
                 + 2 * b.sqrt_hi(zeta) / 64)
    var_field = field_mean_var(7, 64, 6, model)[1] + field_mean_var(56, 64, 6, model)[1]
    return sd_planes**2 + var_field


def t_unit_max(zeta):
    """Upper bound on X - E X for every independent unit of E_T given z_5 (weights at most 2)."""
    laws = b.field_stats(64, 6)[2]
    field_unit = 2 * sum(max(v * v for v in law) for law in laws)
    resp_unit = 2 * 1024 + 2 * (2 * b.sqrt_hi(zeta) / 64 + 1)
    return max(F(field_unit), resp_unit)


def upper_tail(V, M, t):
    """min(Cantelli, Bernstein) for Pr[X - EX >= t], t > 0, sum of variances <= V, units <= M."""
    cant = V / (V + t * t)
    bern = b.exp_hi(-t * t / (2 * (V + M * t / 3)))
    return min(cant, bern)


def terminal_bound(cap_t, m_star, V, M, g5, exact=False):
    """Lemma 7.10: min over x of tail(x - m*) + exp(-4096 g5 (1 - 31 x / S)); Markov branch only."""
    s_eff = lemma_t_threshold(cap_t)
    xmax = s_eff // 31
    if m_star >= xmax:
        return None
    mf, Vf, Mf, gf = float(m_star), float(V), float(M), float(g5)

    def total(x):
        t = x - mf
        tail = min(Vf / (Vf + t * t), math.exp(-t * t / (2 * (Vf + Mf * t / 3))))
        return tail + math.exp(-N_TRY * gf * (1 - 31 * x / s_eff))

    lo = math.ceil(mf) + 1
    step = max(1, (xmax - lo) // 2000)
    best = min(range(lo, xmax + 1, step), key=total)
    best = min(range(max(lo, best - 2 * step), min(xmax, best + 2 * step) + 1, max(1, step // 100)), key=total)
    if not exact:
        return dict(x=best, rho=total(best))
    t = F(best) - m_star
    tail = upper_tail(V, M, t)
    markov = b.exp_hi(-N_TRY * g5 * (1 - F(31 * best, s_eff)))
    return dict(x=best, rho=up(tail + markov), tail=tail, markov=markov, s_eff=s_eff,
                which="Bernstein" if tail < V / (V + t * t) else "Cantelli")


def l5_terminal(caps, mu5, fixed_t, g7, g5, model):
    """Lemma 7.11: min over zeta <= cap_L5 of (1-g7) + 31 E[E_5]/zeta + terminal_bound(zeta)."""
    cap5 = caps["L5"]

    def parts(zeta, exact=False):
        m_star = fixed_t + F(2 * zeta, 4096)
        V = t_variance(zeta, model)
        M = t_unit_max(zeta)
        tb = terminal_bound(caps["T"], m_star, V, M, g5, exact)
        r5 = 1 - g7 + 31 * mu5 / zeta
        return r5, tb, m_star, V, M

    def score(zeta):
        r5, tb, *_ = parts(zeta)
        return float(r5) + (1.0 if tb is None else tb["rho"])

    grid = [cap5 * k // 400 for k in range(40, 401)]
    best = min(grid, key=score)
    fine = [z for z in range(max(1, best - cap5 // 400), min(cap5, best + cap5 // 400) + 1, max(1, cap5 // 40000))]
    best = min(fine, key=score)
    r5, tb, m_star, V, M = parts(best, exact=True)
    r5 = up(r5)
    rt = F(1) if tb is None else tb["rho"]
    return dict(zeta=best, r5=r5, rt=rt, tb=tb, m_star=m_star, V=V, M=M, total=r5 + rt)


def lemma_t_threshold(cap_t):
    """Lemma T': acceptance contains ||z||^2 <= min(S_T, 49152^2) for every legal S_T."""
    assert 5 * 31 * 64 < 2**15
    s_eff = min(cap_t, PAYLOAD_SQ)
    r = math.isqrt(s_eff)
    ceil_sqrt = r if r * r == s_eff else r + 1
    assert 16384 * 9 + (2 * 128 * ceil_sqrt) // 256 <= 196608
    return s_eff


def main():
    print("# Proved constants (completeness.md, numeric appendix)\n")

    print("## L2: overflow of z_2+u_2 for every legal S_2 (carry/argument.md method)")
    base = sum(rho2(F(18, 1000), F(206, 10000), offset=False))
    print(f"check, no offset, archive thetas 0.018/0.0206: {float(base):.10f} (archive 0.0047198061)")
    grid_u = [F(k, 10000) for k in range(140, 200, 5)]
    grid_d = [F(k, 10000) for k in range(160, 230, 5)]
    fu = min(grid_u, key=lambda t: float(rho2(t, F(2, 100))[0]))
    fd = min(grid_d, key=lambda t: float(rho2(F(2, 100), t)[1]))
    t_up, t_dn = rho2(fu, fd)
    r2 = up(t_up + t_dn)
    print(f"theta_up = {fu}, theta_dn = {fd}: upper tail {float(t_up):.6f}, lower tail {float(t_dn):.6f}")
    print(f"rho_2 <= {r2} ({float(r2):.6f})\n")

    print("## E_3 = ||S_3||^2 on the event A_2, every legal S_2 (weight models: same, planes, free)")
    e3s = {}
    for model in MODELS:
        e3 = e3_bound(model)
        e3s[model] = math.ceil(e3["total"])
        print(f"{model}: " + ", ".join(f"{k} {float(v):,.1f}" for k, v in e3.items()))
    print(f"E[E_3 1{{A_2}}] <= {e3s['same']:,} (same), {e3s['planes']:,} (planes), {e3s['free']:,} (free)\n")

    g8, g7, g5 = b.g_rows(8), b.g_rows(7), b.g_rows(5)
    c_, hcap, cut = b.encoding_bound(True)
    eps = b.make_eps(c_, hcap, cut)
    print("## Mask filter and L4 encoding charge")
    print(f"1-g8 = {float(1-g8):.6f}, 1-g7 = {float(1-g7):.6f}, 1-g5 = {float(1-g5):.6f}")
    print(f"encoding charge: eps(E) = min(256H, 256c + (H-c)E/b) with b = {cut}, 256H = {float(256*hcap):.6f}, 256c = {float(256*c_):.3e}")
    print(f"shift weight bound: 62 (free), {float(w_shift('planes')):.6f} (P1, rearrangement)\n")

    rho0, rho1 = F(32792826, 10**10), F(15, 10**10)
    delta = F(94) / F(Q) ** 4 + F(1, 2**141)
    target_f = 2 ** (-128 / N_TRY)
    rows = []

    def evaluate(caps, model):
        m = means(caps, e3s[model], g8, g7, model)
        e4 = up(eps(m["mu4"]))
        lt = l5_terminal(caps, m["mu5"], m["fixed_t"], g7, g5, model)
        proved = rho0 + rho1 + r2 + (1 - g8) + e4 + lt["total"] + delta
        return m, e4, lt, proved

    print("## Per configuration, weight model 'free' (proved table, no layout premise): caps from the planner")
    for name, fname in CONFIGS:
        caps, nbytes, bits = planner(fname)
        m, e4, lt, proved = evaluate(caps, "free")
        print(f"{name}: caps {caps}; planner {nbytes:,} bytes (+{nbytes-73231:,}); SIS bits L4 {bits.get('recursive fold 3')}, L5 {bits.get('recursive fold 4')}, T {bits.get('terminal')}")
        print(f"  E[E_4] <= {float(m['mu4']):,.0f}; eps_enc <= {float(e4):.6f}; E[||z_4||^2 on pass] <= {float(m['y4']):,.0f}; E[E_5] <= {float(m['mu5']):,.0f}; E[E_T] <= {float(m['mu_t']):,.0f} (referee)")
        tb = lt["tb"]
        head = f"  zeta = {lt['zeta']:,} ({lt['zeta'] / caps['L5']:.4f} cap_L5); rho_5 = (1-g7) + 31 E[E_5]/zeta <= {float(lt['r5']):.5f}; m* <= {float(lt['m_star']):,.0f}; floor(S_eff/31) = {lemma_t_threshold(caps['T'])//31:,}"
        print(head)
        if tb is None:
            print("  terminal: m* at or above floor(S_eff/31); no bound (counts as 1)")
        else:
            print(f"  terminal: V <= {float(lt['V']):,.0f} (sd {math.sqrt(lt['V']):,.0f}); M <= {float(lt['M']):,.1f}; x = {tb['x']:,}; {tb['which']} {float(tb['tail']):.3e}; Markov retry {float(tb['markov']):.3e}; rho_T' <= {float(tb['rho']):.6f}")
        allow = target_f - float(proved)
        rows.append((name, nbytes, proved, allow))
        print(f"  proved part P of B = {float(proved):.5f}; allowance for pi_3 + pi_4 + pi_5 at (P+pi)^4096 = 2^-128: {allow:.5f}")
    print()

    for model, label in (("planes", "premise P1 (contiguous digit planes)"), ("same", "premises P1 and P2 (budget.field_seg)")):
        print(f"## Sensitivity, weight model '{model}': {label}")
        for name, fname in CONFIGS:
            caps, nbytes, _ = planner(fname)
            m, e4, lt, proved = evaluate(caps, model)
            print(f"{name} (+{nbytes-73231:,} B): E[E_4] <= {float(m['mu4']):,.0f}; E[E_5] <= {float(m['mu5']):,.0f}; zeta/cap_L5 {lt['zeta'] / caps['L5']:.3f}; rho_5 <= {float(lt['r5']):.5f}; "
                  f"rho_T' <= {float(lt['rt']):.6f}; P {float(proved):.5f}; allowance {target_f - float(proved):.5f}")
        print()

    fname = dict(CONFIGS)[CHOSEN]
    print(f"## Chosen configuration C* = {CHOSEN}, weight model 'free' (all terms rounded up)")
    caps, nbytes, bits = planner(fname)
    m, e4, lt, proved = evaluate(caps, "free")
    tb = lt["tb"]
    print(f"  caps {caps}; planner {nbytes:,} bytes (+{nbytes-73231:,}); SIS bits L4 {bits.get('recursive fold 3')}, L5 {bits.get('recursive fold 4')}, T {bits.get('terminal')}")
    terms = [("rho_0 (L0, carry/argument.md)", rho0), ("rho_1 (L1, carry/argument.md)", rho1),
             ("rho_2 (L2, Lemma 7.2)", r2), ("1 - g8 (L4 pool and inner set)", 1 - g8),
             ("eps_enc (L4 range of z_4+u_4 on G_4)", e4),
             ("rho_5 = 1 - g7 + 31 E[E_5]/zeta (L5 energy, Lemma 7.11)", lt["r5"]),
             ("rho_T' (terminal with retries, Lemma 7.10)", lt["rt"]), ("delta (post-root tensor and pool)", delta)]
    for k, v in terms:
        print(f"  {k}: {float(v):.9f}")
    print(f"  P = {float(up(proved, 10**9)):.9f}")
    allow = math.floor((target_f - float(proved)) * 10**5) / 10**5
    print(f"  allowance for pi_3 + pi_4 + pi_5 (rounded down): {allow:.5f}")
    print(f"  check: (P + allowance)^4096 = 2^{N_TRY * math.log2(float(proved) + allow):.3f}")
    print("  S_4 components: " + "; ".join(f"{k} {float(v):,.1f}" for k, v in m["m4"].items()))
    print("  S_5 components: " + "; ".join(f"{k} {float(v):,.1f}" for k, v in m["m5"].items()))
    print(f"  S_T fixed part (low plane, top-plane 1/4 terms, 63 field entries): {float(m['fixed_t']):,.1f}")
    print(f"  zeta {lt['zeta']:,}; m* {float(lt['m_star']):,.1f}; V {float(lt['V']):,.0f}; M {float(lt['M']):,.1f}; x {tb['x']:,}; x - m* {float(tb['x'] - lt['m_star']):,.0f}; floor(S_T/31) {tb['s_eff']//31:,}")
    print(f"  terminal tail ({tb['which']}) {float(tb['tail']):.3e}; Markov retry factor {float(tb['markov']):.3e}; 1 - 31x/S_T = {float(1 - F(31 * tb['x'], tb['s_eff'])):.6f}")
    print()

    print("## Small terms and the probe cap (policy P)")
    probes = 4096 * (1 + 6 * 4096)
    pow_searches = probes + 4096 * 498
    lg_pow = math.log2(pow_searches) - 128 / math.log(2)
    lg_z = math.log2(94) - 4 * math.log2(Q)
    print(f"fold attempts (probe cap) <= {probes:,} = 2^{math.log2(probes):.3f}")
    print(f"proof-of-work searches <= {pow_searches:,}; each fails w.p. <= e^-128; eps_pow <= 2^{lg_pow:.2f}")
    print(f"PoW hash evaluations <= {pow_searches:,} * 2^19 = 2^{math.log2(pow_searches) + 19:.2f}")
    print(f"tensor factor, pre-root charge <= 94/q^4 = 2^{lg_z:.3f}; per chain (in B) the same")
    print(f"field-challenge pool <= 2^-141 pre-root and per chain (ledger.md, conditional)")
    print(f"delta (per-chain small terms inside B) = {float(delta):.3e}\n")

    print("## Final epsilon: eps <= (P + pi)^4096 + eps_pow + eps_Z + eps_F, pi = pi_3 + pi_4 + pi_5")
    small = 2.0 ** lg_pow + 2.0 ** lg_z + 2.0**-141
    for name, nbytes, proved, allow in rows:
        cells = []
        for pi in (0.05, 0.10, 0.20):
            base = float(proved) + pi
            cells.append(f"pi={pi}: 2^{N_TRY * math.log2(base):,.0f}" if base < 1 else f"pi={pi}: none")
        print(f"{name}: P = {float(proved):.5f}; " + "; ".join(cells))
    print(f"at pi = allowance: (P+pi)^4096 = 2^-128 and eps <= 2^{math.log2(2.0**-128 + small):.3f}")
    print(f"without the tensor charge: eps <= 2^{math.log2(2.0**-128 + 2.0**lg_pow + 2.0**-141):.3f}")


if __name__ == "__main__":
    main()
