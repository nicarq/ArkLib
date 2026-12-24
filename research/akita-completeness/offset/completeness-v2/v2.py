#!/usr/bin/env python3
"""Constants of completeness-v2.md: the per-chain bound B with retries at L4, L5 and T.

Usage: python3 -I v2.py > v2.log

Exact Fraction arithmetic with upward enclosures of exp and sqrt (budget.exp_hi, budget.sqrt_hi).
Imports, read only: offset/budget/budget.py (digit laws, colex law, encoding charge),
offset/completeness/chain.py (Bernstein/Cantelli tail, Lemma T threshold) and offset/hr/finish.py
(pi_3 and the L5 even and odd range bounds from hr/l3.log and hr/l5.log). Parameters are chosen by a
float search and then evaluated exactly; only the exact values are proved.
"""
import csv
import math
import re
import sys
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OFF = HERE.parent
for sub in ("budget", "completeness", "hr"):
    sys.path.insert(0, str(OFF / sub))
import budget as b  # noqa: E402
import chain as ch  # noqa: E402
import finish as fin  # noqa: E402

D = 128
Q = b.Q
N_TRY = 4096
N_ROOT = 256
ONCE = 498
WL = b.logical_weights()
PW = b.packed_weights()
SIGMA2 = F(85, 4)
MASK_W = 31
OP = 31


def up(x, grid=10**9):
    return F(math.ceil(F(x) * grid), grid)


def lg(x):
    return ch.lg(x)


def planner(name):
    text = (HERE / "planner" / name).read_text()
    caps = [int(c) for c in re.findall(r"A_route=L2\(cap=(\d+)", text)]
    nbytes = int(re.search(r"^planner_estimate_bytes\t(\d+)", text, re.M).group(1))
    bits = [float(x) for x in re.findall(r"^sis\t.*?bits=([\d.]+)", text, re.M)]
    return {"L4": caps[0], "L5": caps[1], "T": caps[2]}, nbytes, bits


# ---------------------------------------------------------------- layout premise L (hr.md Section 2)

def layout_s3():
    """Cell kinds, xi-row counts m_e and dependency neighbourhoods N(e) of S_3 (12 rows x 512)."""
    def kind(r, e):
        if r < 6:
            return "top" if (2 * r + e) % 3 == 2 else "low"
        if r < 11:
            return "field"
        return "field" if e < 80 else ("bin" if e < 272 else "zero")

    cols = defaultdict(set)
    for r in range(6):
        for e in range(512):
            n = 512 * r + e
            assert n % 3 == (2 * r + e) % 3
            cols[n // 3].add(e)
    assert len(cols) == 1024 and all(len(c) == 3 or len(c) == 2 for c in cols.values())
    m, nb = [], []
    for e in range(512):
        elems = [(512 * r + e) // 3 for r in range(6)]
        assert len(set(elems)) == 6
        kinds = [kind(r, e) for r in range(12)]
        assert kinds[:6].count("top") == 2 and kinds[:6].count("low") == 4
        m.append(sum(k in ("low", "field") for k in kinds))
        nbr = set()
        for y in elems:
            nbr |= cols[y]
        nb.append(len(nbr))
    return m, nb


def overlap_A():
    a = [sum(WL[k] * PW[(k - j) % D] for k in range(D)) for j in range(D)]
    assert set(a) == {392}
    return 392


def centered_uniform16():
    vals = [F(2 * v + 1, 2) for v in range(-8, 8)]
    s2 = sum(v * v for v in vals) / 16
    m4 = sum(v**4 for v in vals) / 16
    assert s2 == SIGMA2 and m4 <= 3 * s2 * s2
    return s2, m4


def field_tv():
    lo, hi = b.field_range(16, 8)
    lo_digits = -8 * (16**8 - 1) // 15
    hi_digits = 7 * (16**8 - 1) // 15
    assert hi - lo + 1 == Q and lo_digits <= lo and hi <= hi_digits and hi_digits - lo_digits + 1 == 2**32
    return F(330 * 128 * (2**32 - Q), 2**32)


# ---------------------------------------------------------------- L4 entry: Lemma 5 (H-plane concentration)

def l4_entry_constants():
    m, nb = layout_s3()
    a = overlap_A()
    s2, m4 = centered_uniform16()
    tv = field_tv()
    sum_m = sum(m)
    Dm = MASK_W * a * s2 * sum_m

    pis = sorted(b.PI, reverse=True)
    ez2 = 30 * 256 * sum(pis[:56])
    mean_cells = sum_m * F(sum(WL), 4)
    top_cells = 1024 * sum(WL) * (ez2 / 65536 + F(1, 4))
    bin_cells = F(192 * sum(WL))
    EQ = b.WSTAR * (mean_cells + top_cells + bin_cells)

    s_k = [sum(PW[x] * b.PI[(k - x) % D] for x in range(D)) for k in range(D)]
    diag = sum(WL[k] ** 2 * 2 * MASK_W * s_k[k] for k in range(D))
    off = 4 * sum(w * w for w in PW) * (MASK_W * (MASK_W - 1) + (MASK_W - 1))
    EK1 = diag + off
    Sd2 = sum((WL[k] * s_k[k]) ** 2 for k in range(D))
    var_xi = 2 * s2 * s2 * sum(me * EK1 + me * (me - 1) * Sd2 for me in m)
    kop = max(nb[e] * 4 * OP * OP * m[e] for e in range(512))
    ET2 = s2 * kop * EQ
    sdX = b.sqrt_hi(var_xi) + 2 * b.sqrt_hi(ET2)
    VX = sdX * sdX
    Ez = Dm + EQ
    W_TOT = 512 * sum(WL)
    Vt = 2 * (Ez / 1024 + b.sqrt_hi(W_TOT * Ez) / 32 + F(W_TOT, 4))

    e2_32, v2_32 = b.uniform_digit(32)
    mf32, vf32, laws32 = b.field_stats(32, 7)
    fmax32 = sum(max(v * v for v in law) for law in laws32)
    muU = 512 * sum(WL) * e2_32
    VU = 512 * sum(w * w for w in WL) * v2_32
    muF = 108 * sum(WL) * mf32
    VF = 108 * sum(w * w for w in WL) * vf32
    M_LF = max(2 * (256 - e2_32), 2 * (fmax32 - mf32))
    bin4 = F(192 * sum(WL))
    base = muU + muF + bin4 + F(W_TOT, 4) + Dm / 1024
    return dict(m=m, nb=nb, A=a, s2=s2, m4=m4, tv=tv, sum_m=sum_m, sum_m2=sum(x * x for x in m), D=Dm,
                ez2=ez2, mean_cells=mean_cells, top_cells=top_cells, bin_cells=bin_cells, EQ=EQ,
                EK1=EK1, diag=diag, off=off, Sd2=Sd2, var_xi=var_xi, kop=kop, ET2=ET2, VX=VX, Ez=Ez, Vt=Vt,
                muU=muU, VU=VU, muF=muF, VF=VF, V_LF=VU + VF, M_LF=M_LF, bin4=bin4, base=base,
                mean_bound=base + EQ / 1024, W_TOT=W_TOT, e2_32=e2_32, mf32=mf32, vf32=vf32)


def t4in(c, dF, dt, s, q):
    tail_F = ch.upper_tail(c["V_LF"], c["M_LF"], F(dF))
    tail_t = b.cant(c["Vt"], F(dt))
    tail_X = b.cant(c["VX"], 1024 * F(s))
    tail_Q = c["EQ"] / (1024 * F(q))
    parts = dict(tv=c["tv"], fresh=tail_F, top=tail_t, X=tail_X, Q=tail_Q)
    return sum(parts.values()), parts, c["base"] + dF + dt + s + q


# ---------------------------------------------------------------- L5 entry, L5 and T

def resp_stage(polys, field_rings, zeta):
    """Mean, variance sum and unit bound of the energy of a base-64 stage given ||z||^2 <= zeta (Lemma 7.9 under L)."""
    e2_64, v2_64 = b.uniform_digit(64)
    mf64, vf64, laws64 = b.field_stats(64, 6)
    fmax64 = sum(max(v * v for v in law) for law in laws64)
    w1, w2 = sum(WL), sum(w * w for w in WL)
    mean = polys * w1 * e2_64 + F(polys * w1, 4) + field_rings * w1 * mf64 + F(2 * zeta, 4096)
    sd_resp = b.sqrt_hi(polys * w2) * (b.sqrt_hi(v2_64) + F(1, 2)) + 2 * b.sqrt_hi(zeta) / 64
    V = sd_resp * sd_resp + field_rings * w2 * vf64
    M = max(2 * (1024 - e2_64) + 2 * (2 * b.sqrt_hi(zeta) / 64 + 1), 2 * (fmax64 - mf64))
    return mean, V, M


def evaluate(caps, prm, consts, odd_cache, exact=True):
    c = consts
    g8, g7, g5 = b.g_rows(8), b.g_rows(7), b.g_rows(5)
    cap4, cap5, capT = caps["L4"], caps["L5"], caps["T"]
    T4in, p4parts, E4 = t4in(c, prm["dF"], prm["dt"], prm["s"], prm["q"])
    eps4 = EPS(E4)
    a4 = g8 * (1 - F(31) * E4 / cap4)
    p4 = a4 - eps4
    assert p4 > 0
    T4ex = b.exp_hi(-N_TRY * p4)
    rbar = (a4 + 1 - g8) / p4

    mu5, V5, M5 = resp_stage(256, 64, cap4)
    if cap4 not in odd_cache:
        odd_cache[cap4] = fin.odd_worst(BFUN, F(cap4))[0]
    odd = odd_cache[cap4]
    E5 = mu5 + prm["d5"]
    tail5 = ch.upper_tail(V5, M5, F(prm["d5"]))
    th5 = F(prm["th5"])
    T5in_E = rbar * tail5
    T5in_pi = (rbar * EVEN + odd) / th5
    x5 = g7 * (1 - F(31) * E5 / cap5)
    p5 = x5 - th5
    assert p5 > 0
    T5ex = b.exp_hi(-N_TRY * p5)

    mT, VT, MT = resp_stage(128, 63, cap5)
    s_eff = ch.lemma_t_threshold(capT)
    xT = F(prm["xT"])
    assert mT < xT <= s_eff // 31
    tailT = ch.upper_tail(VT, MT, xT - mT)
    TTin = tailT / p5
    TTex = b.exp_hi(-N_TRY * g5 * (1 - 31 * xT / s_eff))

    terms = dict(rho0=RHO0, rho1=RHO1, rho2=RHO2, pi3=PI3, T4in=T4in, T4ex=T4ex, T5in_E=T5in_E, T5in_pi=T5in_pi,
                 T5ex=T5ex, TTin=TTin, TTex=TTex, delta=DELTA)
    Bv = sum(terms.values())
    return dict(terms=terms, B=Bv, E4=E4, eps4=eps4, a4=a4, p4=p4, rbar=rbar, p4parts=p4parts, mu5=mu5, V5=V5, M5=M5,
                E5=E5, tail5=tail5, odd=odd, x5=x5, p5=p5, mT=mT, VT=VT, MT=MT, xT=xT, tailT=tailT, s_eff=s_eff,
                g8=g8, g7=g7, g5=g5)


# ---------------------------------------------------------------- float search for the analysis parameters

def float_B(caps, prm, c, odd):
    g8, g7, g5 = (float(b.g_rows(k)) for k in (8, 7, 5))
    cap4, cap5, capT = (float(caps[k]) for k in ("L4", "L5", "T"))

    def tail(V, M, t):
        if t <= 0:
            return 1.0
        return min(V / (V + t * t), math.exp(-t * t / (2 * (V + M * t / 3))))

    dF, dt, s, q, d5, th5, xT = (prm[k] for k in ("dF", "dt", "s", "q", "d5", "th5", "xT"))
    if min(dF, dt, s, q, d5) <= 0:
        return 9.0
    E4 = float(c["base"]) + dF + dt + s + q
    T4 = (float(c["tv"]) + tail(float(c["V_LF"]), float(c["M_LF"]), dF) + float(c["Vt"]) / (float(c["Vt"]) + dt * dt)
          + float(c["VX"]) / (float(c["VX"]) + (1024 * s) ** 2) + float(c["EQ"]) / (1024 * q))
    a4 = g8 * (1 - 31 * E4 / cap4)
    p4 = a4 - float(EPS(int(E4) + 1))
    if p4 <= 0:
        return 9.0
    rbar = (a4 + 1 - g8) / p4
    mu5, V5, M5 = FLOATS5[caps["L4"]]
    E5 = mu5 + d5
    x5 = g7 * (1 - 31 * E5 / cap5)
    p5 = x5 - th5
    if p5 <= 0 or th5 <= 0:
        return 9.0
    mT, VT, MT = FLOATST[caps["L5"]]
    if xT <= mT or xT > capT / 31:
        return 9.0
    rest = (math.exp(-N_TRY * p4) + rbar * tail(V5, M5, d5) + (rbar * float(EVEN) + float(odd)) / th5
            + math.exp(-N_TRY * p5) + tail(VT, MT, xT - mT) / p5 + math.exp(-N_TRY * g5 * (1 - 31 * xT / capT)))
    return float(RHO0 + RHO1 + RHO2 + PI3) + T4 + rest


def search(caps, c, odd):
    x5 = float(b.g_rows(7)) * (1 - 31 * (FLOATS5[caps["L4"]][0] + 6e5) / caps["L5"])
    prm = dict(dF=300000.0, dt=30000.0, s=300000.0, q=600000.0, d5=600000.0, th5=max(x5 - 0.003, x5 / 2),
               xT=float(FLOATST[caps["L5"]][0]) + 1.2e6)
    scale = dict(dF=2e5, dt=2e4, s=2e5, q=4e5, d5=3e5, th5=0.02, xT=4e5)
    best = float_B(caps, prm, c, odd)
    for _ in range(60):
        moved = False
        for k in prm:
            for sgn in (1, -1):
                trial = dict(prm)
                trial[k] = prm[k] + sgn * scale[k]
                val = float_B(caps, trial, c, odd)
                if val < best:
                    best, prm, moved = val, trial, True
        if not moved:
            scale = {k: v / 2 for k, v in scale.items()}
    out = {k: int(round(v)) for k, v in prm.items() if k != "th5"}
    out["th5"] = F(round(prm["th5"] * 10**6), 10**6)
    return out


# ---------------------------------------------------------------- measurements (runs/results.tsv, un-offset prover)

def measurements():
    rows = list(csv.DictReader(open(OFF / "runs" / "results.tsv"), delimiter="\t"))
    seen, live = set(), []
    for r in rows:
        if r["transcript"] and not r["transcript"].startswith("0-") and r["transcript"] not in seen:
            seen.add(r["transcript"])
            live.append(r)
    en = [list(map(int, r["transcript"].split("-"))) for r in live]
    col = lambda k: [float(r[k]) for r in live]  # noqa: E731
    return dict(
        n=len(live),
        S4=max(x[3] for x in en), S5=max(x[4] for x in en), ST=max(x[5] for x in en),
        S4att=max(col("L3_succ_max")), S5att=max(col("L4_succ_max")), STatt=max(col("L5_succ_max")),
        S4mean=max(col("L3_succ_mean")), S5mean=max(col("L4_succ_mean")), STmean=max(col("L5_succ_mean")),
        S4mm=sum(col("L3_succ_mean")) / len(live), S5mm=sum(col("L4_succ_mean")) / len(live),
        STmm=sum(col("L5_succ_mean")) / len(live),
        L3fail=max(int(r["L3_range_fail"]) for r in live), L5fail=sum(int(r["L5_range_fail"]) for r in live),
        L4cap=sum(int(r["L4_cap_fail"]) for r in live), L5cap=sum(int(r["L5_cap_fail"]) for r in live),
        Tcap=sum(int(r["T_cap_fail"]) for r in live), att=sum(int(r["L4_tried"]) for r in live),
        L5rate=min(col("L5_rate")), L4rate=min(col("L4_rate")), Trate=min(col("T_rate")),
        maxS3=max(x[2] for x in en), live=live)


# ---------------------------------------------------------------- main

PI3, _KS, EVEN = fin.read_logs()
BFUN = fin.make_B(_KS)
RHO0 = F(32792826, 10**10)
RHO1 = F(15, 10**10)
RHO2 = F(1712285877, 2 * 10**11)
DELTA = F(94, Q**4) + F(1, 2**141)
_c, _h, _cut = b.encoding_bound(True)
EPS = b.make_eps(_c, _h, _cut)
FLOATS5, FLOATST = {}, {}


def fmt(x, nd=6):
    return f"{float(x):,.{nd}f}"


def report(label, caps, nbytes, bits, consts, odd_cache):
    for cap4 in (caps["L4"],):
        FLOATS5[cap4] = tuple(float(v) for v in resp_stage(256, 64, cap4))
    FLOATST[caps["L5"]] = tuple(float(v) for v in resp_stage(128, 63, caps["L5"]))
    if caps["L4"] not in odd_cache:
        odd_cache[caps["L4"]] = fin.odd_worst(BFUN, F(caps["L4"]))[0]
    prm = search(caps, consts, odd_cache[caps["L4"]])
    r = evaluate(caps, prm, consts, odd_cache)
    print(f"\n## Configuration {label}: caps L4 {caps['L4']:,}, L5 {caps['L5']:,}, T {caps['T']:,}; planner {nbytes:,} bytes; "
          f"SIS bits {', '.join(f'{x:.3f}' for x in bits)} (min {min(bits):.3f})")
    print(f"parameters: delta_F {prm['dF']:,}, delta_t {prm['dt']:,}, s {prm['s']:,}, q {prm['q']:,}, delta_5 {prm['d5']:,}, "
          f"theta_5 {float(prm['th5']):.6f}, x_T {prm['xT']:,}")
    print(f"E*_4 = {fmt(r['E4'], 1)} (cap_L4/31 = {caps['L4'] / 31:,.1f}); eps(E*_4) = {fmt(up(r['eps4']), 9)}; "
          f"a_4 = {fmt(r['a4'], 9)}; p_4 >= {fmt(r['p4'], 9)}; rbar_4 = {fmt(up(r['rbar']), 9)}")
    pp = r["p4parts"]
    print("T_4in parts: " + ", ".join(f"{k} {float(up(v, 10**12)):.9f}" for k, v in pp.items()))
    print(f"L5 entry: mu_5(cap_L4) = {fmt(r['mu5'], 1)}, V_5 = {fmt(r['V5'], 0)} (sd {math.sqrt(r['V5']):,.0f}), M_5 = {fmt(r['M5'], 1)}; "
          f"E*_5 = {fmt(r['E5'], 1)}; Bernstein tail {float(r['tail5']):.3e}; odd(cap_L4) = {fmt(up(r['odd']), 9)}; even = {fmt(up(EVEN), 9)}")
    print(f"L5: x_5 = g_7(1 - 31 E*_5/cap_L5) = {fmt(r['x5'], 9)}; p_5min = {fmt(r['p5'], 9)}")
    print(f"T: m*(cap_L5) = {fmt(r['mT'], 1)}, V_T = {fmt(r['VT'], 0)} (sd {math.sqrt(r['VT']):,.0f}), M_T = {fmt(r['MT'], 1)}; "
          f"x_T = {r['xT']:,} ({float((r['xT'] - r['mT']) / F(math.isqrt(int(r['VT'])))):.2f} sd); S_eff = {r['s_eff']:,}; "
          f"tail {float(r['tailT']):.3e}")
    for k, v in r["terms"].items():
        print(f"   {k:8s} {float(up(v, 10**12)):.12f}   ({float(v):.4e}, rounded up on a 1e-12 grid)")
    Bu = up(r["B"])
    nmin = math.ceil(128 / -lg(Bu))
    print(f"B <= {float(Bu):.9f}; log2 B^{N_ROOT} <= {N_ROOT * lg(Bu) + 1e-9:.3f}; smallest N with B^N <= 2^-128: {nmin}")
    return r, prm, Bu


def main():
    print("# completeness-v2 constants (exact unless tagged float)\n")
    print("## Hash budget and proof of work at N = 256 root phases")
    att = N_ROOT * (1 + 6 * N_TRY)
    searches = att + N_ROOT * ONCE
    eps_pow = searches * b.exp_hi(-128)
    print(f"fold attempts {att:,}; PoW searches {searches:,}; eps_pow <= {searches:,} e^-128 = 2^{lg(eps_pow):.3f}")
    print("hash evaluations: 2^41.614 argued, 2^42.022 under the code-only E_plan bound (soundness-fprime/qmax.log, N = 256)")
    eZ, eF = F(94, Q**4), F(1, 2**141)
    print(f"eps_Z = 94/q^4 = 2^{lg(eZ):.3f}; eps_F = 2^-141")

    consts = l4_entry_constants()
    c = consts
    print("\n## Layout checks under premise L")
    print(f"A_j = sum_k w_k omega_(k-j) = {c['A']} for all 128 shifts (asserted)")
    print(f"S_3 xi rows per column: m_e in {sorted(set(c['m']))}, sum {c['sum_m']:,}, sum of squares {c['sum_m2']:,}; "
          f"dependency neighbourhood |N(e)| <= {max(c['nb'])}")
    print(f"centered uniform digit on [-8,7]: sigma^2 = {c['s2']}, m4 = {c['m4']} <= 3 sigma^4 = {3 * c['s2'] ** 2} (platykurtic)")
    print(f"field-digit product coupling: TV <= 42,240 * 99 / 2^32 = {float(c['tv']):.6e}")

    print("\n## L4 entry constants (Lemma 5.4)")
    print(f"D = 31*392*sigma^2*{c['sum_m']} = {fmt(c['D'], 1)}; D/1024 = {fmt(c['D'] / 1024, 1)}")
    print(f"E z_2,i^2 <= {fmt(c['ez2'], 3)}; E Q <= W* ({fmt(b.WSTAR, 6)}) x ({fmt(c['mean_cells'], 0)} + {fmt(c['top_cells'], 1)} + {fmt(c['bin_cells'], 0)}) "
          f"= {fmt(c['EQ'], 1)}; E Q/1024 = {fmt(c['EQ'] / 1024, 1)}")
    print(f"E||K_r||_F^2 <= {fmt(c['diag'], 1)} + {fmt(c['off'], 0)} = {fmt(c['EK1'], 1)}; sum_k d_k^2 = {fmt(c['Sd2'], 1)}")
    print(f"Var(Xi) <= {fmt(c['var_xi'], 0)} (sd/1024 = {math.sqrt(c['var_xi']) / 1024:,.1f}); "
          f"sup ||K^xi_e||_op |N(e)| <= {c['kop']:,}; E(sum T)^2 <= {fmt(c['ET2'], 0)} (2 sd/1024 = {2 * math.sqrt(c['ET2']) / 1024:,.1f})")
    print(f"V_X <= {fmt(c['VX'], 0)} (sd/1024 = {math.sqrt(c['VX']) / 1024:,.1f}); E||z_3||_w^2 <= {fmt(c['Ez'], 1)}; V_t <= {fmt(c['Vt'], 1)} (sd {math.sqrt(c['Vt']):,.1f})")
    print(f"fresh parts: low {fmt(c['muU'], 1)}, field {fmt(c['muF'], 3)}, V_LF = {fmt(c['V_LF'], 0)} (sd {math.sqrt(c['V_LF']):,.0f}), "
          f"unit bound {fmt(c['M_LF'], 3)}; binary <= {c['bin4']:,}")
    print(f"base of E*_4 (no slack) = {fmt(c['base'], 1)}; mean bound E[E(S_4)] <= {fmt(c['mean_bound'], 1)}")

    odd_cache = {}
    results = {}
    main_name = "L4x1_L5x1.1_Tx1.tsv"
    for label, name in (("C1 (main)", main_name), ("L4x1.02 L5x1.1", "L4x1.02_L5x1.1_Tx1.tsv"),
                        ("L4x1 L5x1.116", "L4x1_L5x1.116_Tx1.tsv")):
        caps, nbytes, bits = planner(name)
        results[label] = (caps, nbytes) + report(label, caps, nbytes, bits, consts, odd_cache)

    caps, nbytes, bits = planner("L4x1_L5x1_Tx1.tsv")
    results["published"] = (caps, nbytes) + report("published caps (L4x1 L5x1 Tx1)", caps, nbytes, bits, consts, odd_cache)
    Bp = results["published"][4]
    print(f"published caps at N = {N_ROOT}: B^{N_ROOT} <= 2^{N_ROOT * lg(Bp) + 1e-9:.3f}, so the abort bound is "
          f"< 2^{math.log2(2.0 ** (N_ROOT * lg(Bp) + 1e-9) + 2.0 ** lg(eps_pow) + 2.0 ** lg(eZ) + 2.0 ** lg(eF)) + 1e-6:.4f} [float sum]")

    caps, nbytes, r, prm, Bu = results["C1 (main)"]
    print("\n## Final bound, configuration C1")
    total = [N_ROOT * lg(Bu) + 1e-9, lg(eps_pow), lg(eZ), lg(eF)]
    s = sum(2.0**t for t in total)
    print(f"Pr[P aborts] <= B^256 + eps_pow + eps_Z + eps_F = 2^{total[0]:.3f} + 2^{total[1]:.3f} + 2^{total[2]:.3f} + 2^{total[3]:.3f} "
          f"< 2^{math.log2(s) + 1e-6:.4f} [float sum of four powers of two]")

    print("\n## Measurements against proved bounds (runs/results.tsv; un-offset published prover, indicative only)")
    m = measurements()
    def rel(x, y):
        return "below" if x <= y else "ABOVE"

    print(f"{m['n']} distinct nonzero transcripts, {m['att']:,} attempts per stage in total")
    for lab, kept, att_, thr, key in (("E(S_4)", m["S4"], m["S4att"], r["E4"], "L3_succ_max"),
                                      ("E(S_5)", m["S5"], m["S5att"], r["E5"], "L4_succ_max"),
                                      ("E(S_T)", m["ST"], m["STatt"], r["xT"], "L5_succ_max")):
        over = [x["name"] for x in m["live"] if float(x[key]) > thr]
        print(f"{lab}: kept max {kept:,} ({rel(kept, thr)}), largest admitted attempt {att_:,.0f} ({rel(att_, thr)}) "
              f"threshold {float(thr):,.0f}; transcripts with some admitted attempt above it: {len(over)} {over}")
    print(f"mean of per-run means: S_4 {m['S4mm']:,.0f} <= {float(c['mean_bound']):,.0f}; S_5 {m['S5mm']:,.0f} <= mu_5 {float(r['mu5']):,.0f}; "
          f"S_T {m['STmm']:,.0f} <= m* {float(r['mT']):,.0f}")
    sdF4 = math.sqrt(108 * 416 * float(c["vf32"]))
    sdF5 = math.sqrt(64 * 416 * float(b.field_stats(64, 6)[1]))
    sdFT = math.sqrt(63 * 416 * float(b.field_stats(64, 6)[1]))
    print(f"largest per-run mean minus the proved mean bound, in sd of the per-run field draw: S_4 {m['S4mean'] - float(c['mean_bound']):+,.0f} "
          f"({(m['S4mean'] - float(c['mean_bound'])) / sdF4:+.2f} sd of {sdF4:,.0f}); S_5 {m['S5mean'] - float(r['mu5']):+,.0f} "
          f"({(m['S5mean'] - float(r['mu5'])) / sdF5:+.2f} sd of {sdF5:,.0f}); S_T {m['STmean'] - float(r['mT']):+,.0f} "
          f"({(m['STmean'] - float(r['mT'])) / sdFT:+.2f} sd of {sdFT:,.0f})")
    print(f"L3 range failures: max {m['L3fail']} of 4,096 = {m['L3fail'] / 4096:.4f} <= pi_3 bound {float(PI3):.6f}")
    print(f"L5 range failures: {m['L5fail']} of {m['att']:,} = {m['L5fail'] / m['att']:.2e} <= even + odd bound {float(EVEN + r['odd']):.6f}")
    print(f"cap rejections: L4 {m['L4cap']}, L5 {m['L5cap']}, T {m['Tcap']}; lowest admission rates L4 {m['L4rate']}, L5 {m['L5rate']}, T {m['Trate']} "
          f">= p_4 {float(r['p4']):.6f}, p_5min {float(r['p5']):.6f}, g_5(1-31x_T/cap_T) {float(r['g5'] * (1 - 31 * r['xT'] / r['s_eff'])):.6f}")
    print(f"E(S_3) kept max {m['maxS3']:,}")


if __name__ == "__main__":
    main()
