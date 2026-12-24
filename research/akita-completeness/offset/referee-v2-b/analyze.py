#!/usr/bin/env python3
"""Aggregate out/*.json from sim.py and compare with the proved bounds of completeness-v2.md (v2.log).

Usage: python analyze.py out > analyze.log
A proportion is reported with its 95% upper Clopper-Pearson-style bound (3/n when the count is 0,
otherwise p + 2 sd). A mean is reported with its standard error.
"""
import json
import math
import sys
from collections import defaultdict
from pathlib import Path

PROVED = dict(
    rho2=0.008561429385, pi3=0.119194, D=1210582240.0, sdXi=math.sqrt(55040982752412), EQ=39879986.0,
    Ez3w=1250462226.0, sdX=math.sqrt(1085296444798274), Ez2=105744.44, ES4_mean=23545442.8, E4=24558997.5,
    T4in=0.089525291961, muLF=9805824 + 12446784.234, sdLF=53279.0, p4=0.018644655, rbar=1.3976427,
    mu5=44476455.5, E5=45049062.5, tail5=1.049e-3, even=0.017913084, odd=0.003845529, x5=0.127995951,
    p5=0.001885951, theta5=0.126110, mT=34698785.0, xT=36098785.0, accT=0.014281, B=0.451487606,
    rho0=0.0032792826, rho1=1.5e-9, cap4_31=776026197 / 31, H_slack=28672.0, Vt_sd=1802.3)


def mean_sd(xs):
    n = len(xs)
    if n == 0:
        return float("nan"), float("nan"), 0
    m = sum(xs) / n
    v = sum((x - m) ** 2 for x in xs) / (n - 1) if n > 1 else 0.0
    return m, math.sqrt(v), n


def prop(k, n):
    if n == 0:
        return "n/a"
    p = k / n
    ub = 3 / n if k == 0 else p + 2 * math.sqrt(p * (1 - p) / n)
    return f"{k}/{n} = {p:.3e} (95% ub {ub:.3e})"


def load(outdir):
    groups = defaultdict(list)
    rates = defaultdict(list)
    for f in sorted(Path(outdir).glob("*.json")):
        d = json.loads(f.read_text())
        name = f.stem.rsplit("_", 1)[0]
        groups[name].extend(d["chains"])
        rates[name].append(d["filter_rate"])
    return groups, rates


def report(name, ch, rate):
    P = PROVED
    n = len(ch)
    print(f"\n## {name}: {n} chains; filter acceptance {sum(rate) / len(rate):.4f}")
    k2 = sum(c["L2_fail"] for c in ch)
    k3 = sum(c["L3_fail"] for c in ch)
    print(f"L2 range failure          {prop(k2, n)}   proved rho_2 <= {P['rho2']:.6f}")
    print(f"L3 range failure (pi_3)    {prop(k3, n)}   proved pi_3 <= {P['pi3']:.6f}")
    m, s, _ = mean_sd([c["Xi"] for c in ch])
    print(f"Xi                         mean {m:,.0f} (se {s / math.sqrt(n):,.0f}), sd {s:,.0f}   proved E Xi = D = {P['D']:,.0f} "
          f"(diff {(m - P['D']) / (s / math.sqrt(n)):+.2f} se), sd(Xi) <= {P['sdXi']:,.0f}")
    m, s, _ = mean_sd([c["Q"] for c in ch])
    print(f"Q                          mean {m:,.0f} (se {s / math.sqrt(n):,.0f}), sd {s:,.0f}, max {max(c['Q'] for c in ch):,.0f}   "
          f"proved E Q <= {P['EQ']:,.0f}")
    m, s, _ = mean_sd([c["z3w"] for c in ch])
    print(f"||z_3||_w^2                mean {m:,.0f} (se {s / math.sqrt(n):,.0f}), sd {s:,.0f}   proved E <= {P['Ez3w']:,.0f}")
    m, s, _ = mean_sd([c["Xi"] - P["D"] + c["cross"] for c in ch])
    print(f"X = Xi - D + 2 sum T       mean {m:,.0f}, sd {s:,.0f}   proved sd(X) <= {P['sdX']:,.0f}")
    m, s, _ = mean_sd([c["H"] - c["z3w"] / 1024 for c in ch])
    print(f"H - ||z_3||_w^2/1024       mean {m:,.1f}, sd {s:,.1f}   proved E[H|z_3] - ||z_3||^2_w/1024 <= {P['H_slack']:,.0f}, sd(H - E[H|z_3]) <= {P['Vt_sd']}")
    m, s, _ = mean_sd([c["U"] + c["Phi4"] for c in ch])
    print(f"U + Phi_4                  mean {m:,.0f}, sd {s:,.0f}   proved mean {P['muLF']:,.0f}, sd {P['sdLF']:,.0f}")
    e4 = [c["E_S4"] for c in ch]
    m, s, _ = mean_sd(e4)
    print(f"E(S_4)                     mean {m:,.0f} (se {s / math.sqrt(n):,.0f}), sd {s:,.0f}, max {max(e4):,.0f}   "
          f"proved mean <= {P['ES4_mean']:,.0f}; E*_4 = {P['E4']:,.0f}; cap_L4/31 = {P['cap4_31']:,.0f}")
    print(f"Pr[E(S_4) > E*_4]          {prop(sum(x > P['E4'] for x in e4), n)}   proved T_4in <= {P['T4in']:.6f}")
    # L4 per attempt (good S_4 = legal and E <= E*_4)
    good = [c for c in ch if c["S4_legal"] and c["E_S4"] <= P["E4"]]
    att = [a for c in good for a in c["L4_att"]]
    na = len(att)
    cap = sum(a[1] for a in att)
    adm = sum(a[1] and a[2] for a in att)
    rng_fail = sum(a[1] and not a[2] for a in att)
    print(f"L4 one attempt, good S_4:  admitted {prop(adm, na)}; cap pass {prop(cap, na)}; cap pass but range fail {prop(rng_fail, na)}   "
          f"proved p_4 >= {P['p4']:.6f}, range eps <= 1.571e-04")
    ratios = [a[0] / (31 * c["E_S4"]) for c in good for a in c["L4_att"]]
    m, s, _ = mean_sd(ratios)
    print(f"||z_4||^2 / (31 E(S_4))    mean {m:.5f} (se {s / math.sqrt(len(ratios)):.5f}), sd {s:.5f}   Markov identity on I: exactly 1 in mean")
    sel = cap / adm if adm else float("inf")
    print(f"selection ratio Pr[A'_4]/p (pooled)  {sel:.5f}   proved rbar_4 <= {P['rbar']}")
    used = [c["L4_used"] for c in ch if c.get("L4_used")]
    print(f"L4 nonces used: max {max(used) if used else None}; exhausted {sum(c.get('L4_exhausted', False) for c in ch)}")
    e5sel = [c["E_S5"] for c in ch if "E_S5" in c]
    m, s, k = mean_sd(e5sel)
    print(f"E(S_5), selected           mean {m:,.0f} (se {s / math.sqrt(k):,.0f}), sd {s:,.0f}, max {max(e5sel):,.0f}   proved mu_5 = {P['mu5']:,.0f}; E*_5 = {P['E5']:,.0f}")
    print(f"Pr[selected E(S_5) > E*_5] {prop(sum(x > P['E5'] for x in e5sel), k)}   proved T_5in energy <= {P['rbar'] * P['tail5']:.3e}")
    e5att = [a[3] for c in good for a in c["L4_att"] if a[1]]
    print(f"Pr[one L4 attempt E(S_5) > E*_5]  {prop(sum(x > P['E5'] for x in e5att), len(e5att))}   proved tail_5 <= {P['tail5']:.3e}")
    a5 = [a for c in ch for a in c.get("L5_att", [])]
    n5 = len(a5)
    print(f"L5 one attempt:            cap pass {prop(sum(a[1] for a in a5), n5)} (proved x_5 >= {P['x5']}); "
          f"even-position range fail {prop(sum(a[2] for a in a5), n5)} (proved E pi_even <= {P['even']}); "
          f"odd {prop(sum(a[3] for a in a5), n5)} (proved <= {P['odd']}); admitted {prop(sum(a[1] and not (a[2] or a[3]) for a in a5), n5)} (proved >= {P['p5']})")
    per_state = [sum(a[2] or a[3] for a in c["L5_att"]) / len(c["L5_att"]) for c in ch if c.get("L5_att")]
    print(f"pi_5(S_5) estimate per state (8+ attempts): max {max(per_state):.4f}; states above theta_5 = {P['theta5']}: "
          f"{prop(sum(x > P['theta5'] for x in per_state), len(per_state))}   proved Pr <= {(P['rbar'] * P['even'] + P['odd']) / P['theta5']:.4f}")
    eT = [c["E_ST"] for c in ch if "E_ST" in c]
    m, s, k = mean_sd(eT)
    print(f"E(S_T), selected           mean {m:,.0f} (se {s / math.sqrt(k):,.0f}), sd {s:,.0f}, max {max(eT):,.0f}   proved m* = {P['mT']:,.0f}; x_T = {P['xT']:,.0f}")
    print(f"Pr[E(S_T) > x_T]           {prop(sum(x > P['xT'] for x in eT), k)}   proved T_Tin <= 1.2e-18")
    aT = [a for c in ch for a in c.get("T_att", [])]
    print(f"T one attempt accepted     {prop(sum(a[1] for a in aT), len(aT))}   proved >= {P['accT']}; max payload {max(a[2] for a in aT):,} bits")
    fail = sum(c["L2_fail"] or c["L3_fail"] or c.get("L4_exhausted", False) or c.get("L5_exhausted", False)
               or c.get("T_exhausted", False) for c in ch)
    print(f"chain failure L2..T        {prop(fail, n)}; plus cited rho_0 + rho_1 = {P['rho0'] + P['rho1']:.6f} -> "
          f"B_sim = {fail / n + P['rho0'] + P['rho1']:.4f}   proved B <= {P['B']}")


def main():
    groups, rates = load(sys.argv[1])
    print("# referee-v2-b Monte Carlo against completeness-v2.md (sampled, not a proof)")
    allc = []
    for name in sorted(groups):
        report(name, groups[name], rates[name])
        allc.extend(groups[name])


if __name__ == "__main__":
    main()
