#!/usr/bin/env python3
"""Compare the simulated rates in logs/ with the proved bounds. Sampled values only.

Intervals: Wilson 95% for a proportion, exact one-sided 95% upper limit 1 - 0.05^(1/n) for a zero count,
mean +- 1.96 standard errors for a mean. Run: python3 -I analyze.py logs > logs/analyze.log
"""
import re
import sys
from math import sqrt
from pathlib import Path

BOUND = {
    "rho_2": 0.008561429385, "pi_3": 0.119194, "T_4in": 0.089525291961, "eps4": 0.000157056,
    "p4": 0.018644655, "tail5_att": 1.049e-3, "T5_energy": 0.001466622266, "even": 0.017913084,
    "odd": 0.003845529, "p5min": 0.001885951, "T_Tin": 1.2e-18, "pT": 0.014281, "B": 0.451487605665,
    "rho_0": 0.003279282600, "rho_1": 0.000000001500, "rbar_even": 1.397642700 * 0.017913084,
    "theta_5": 0.126110,
}


def wilson(k, n):
    if n == 0:
        return (0.0, 0.0, 1.0)
    if k == 0:
        return (0.0, 0.0, 1 - 0.05 ** (1 / n))
    z = 1.96
    p = k / n
    den = 1 + z * z / n
    c = (p + z * z / (2 * n)) / den
    h = z * sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / den
    return (p, c - h, c + h)


def fmt(t):
    return f"{t[0]:.3e} [{t[1]:.3e}, {t[2]:.3e}]"


def kv(line, start=1):
    toks = line.split()
    out = {}
    i = start
    while i + 1 < len(toks):
        try:
            out[toks[i]] = float(toks[i + 1])
            i += 2
        except ValueError:
            i += 1
    return out


def main():
    d = Path(sys.argv[1])
    worst = {}

    def note(key, val_hi, name):
        if key not in worst or val_hi > worst[key][0]:
            worst[key] = (val_hi, name)

    print("== full chains (one sample = one candidate chain from a fixed S_2)")
    for f in sorted(d.glob("chain_*.log")) + sorted(d.glob("l23_*.log")):
        txt = f.read_text().splitlines()
        rows = {l.split()[0]: l for l in txt if l.strip()}
        if "chains" not in rows:
            continue
        c = kv(rows["chains"], 0)
        n = int(c["chains"])
        print(f"-- {f.name}: {rows.get('input', '')}")
        l2 = wilson(int(c["fail_L2"]), n)
        n3 = n - int(c["fail_L2"])
        l3 = wilson(int(c["fail_L3"]), n3)
        k3 = kv(rows["L3"])
        m3, s3 = k3["mean_bad_coords"], k3["sd"]
        se3 = s3 / sqrt(n3)
        print(f"   L2 any out of range      {fmt(l2)}   proved rho_2 {BOUND['rho_2']:.3e}")
        print(f"   L3 any out of range      {fmt(l3)}   proved pi_3 {BOUND['pi_3']:.3e}")
        print(f"   L3 expected bad coords   {m3:.5f} +- {1.96 * se3:.5f}   proved pi_3 {BOUND['pi_3']:.5f}  ratio {m3 / BOUND['pi_3']:.3f}")
        note("rho_2", l2[2], f.name); note("pi_3 (any)", l3[2], f.name); note("pi_3 (expected count)", m3 + 1.96 * se3, f.name)
        if "S4" in rows:
            s4 = kv(rows["S4"]); a4 = kv(rows["L4"])
            n4 = int(s4["n"])
            e4 = wilson(int(s4["gt_E4star"]), n4)
            print(f"   E(S_4) mean {s4['mean']:.0f} sd {s4['sd']:.0f} max {s4['max']:.0f}; (E*_4 - mean)/sd = {(24558997.5 - s4['mean']) / s4['sd']:.1f}")
            print(f"   Pr[E(S_4) > E*_4]        {fmt(e4)}   proved T_4in {BOUND['T_4in']:.3e}")
            na = int(a4["attempts"])
            print(f"   L4 one attempt: cap fail {fmt(wilson(int(a4['cap_fail']), na))}; range fail {fmt(wilson(int(a4['range_fail']), na))} (proved eps {BOUND['eps4']:.3e}); admitted {fmt(wilson(int(a4['admitted']), na))} (proved >= {BOUND['p4']:.4f}); E(S_5)>E*_5 {fmt(wilson(int(a4['e5_gt_E5star']), na))} (proved {BOUND['tail5_att']:.3e}); mean ratio {a4['mean_ratio']:.5f}; max attempts used {int(a4['max_used'])}")
            note("T_4in", e4[2], f.name); note("eps(E*_4) on reached S_4", wilson(int(a4['range_fail']), na)[2], f.name)
        if "S5" in rows:
            s5 = kv(rows["S5"]); a5 = kv(rows["L5"])
            n5 = int(s5["n"]); na = int(a5["attempts"])
            e5 = wilson(int(s5["gt_E5star"]), n5)
            ev, od = wilson(int(a5["even_fail"]), na), wilson(int(a5["odd_fail"]), na)
            print(f"   E(S_5) selected mean {s5['mean']:.0f} sd {s5['sd']:.0f} max {s5['max']:.0f}; Pr[> E*_5] {fmt(e5)}  proved {BOUND['T5_energy']:.3e}")
            print(f"   L5 one attempt: cap fail {fmt(wilson(int(a5['cap_fail']), na))}; even fail {fmt(ev)} (proved rbar*even {BOUND['rbar_even']:.3e}); odd fail {fmt(od)} (proved {BOUND['odd']:.3e}); admitted {fmt(wilson(int(a5['admitted']), na))}; max attempts used {int(a5['max_used'])}")
            rng = wilson(int(a5["even_fail"]) + int(a5["odd_fail"]), na)
            print(f"   Markov from the mean: Pr[pi_5(S_5) > theta_5] <= {rng[2] / BOUND['theta_5']:.3e} (upper limit / theta_5)   proved state term 0.229")
            note("T_5in energy", e5[2], f.name); note("L5 even", ev[2], f.name); note("L5 odd", od[2], f.name)
        if "ST" in rows:
            sT = kv(rows["ST"]); aT = kv(rows["T"])
            nT = int(sT["n"]); na = int(aT["attempts"])
            print(f"   E(S_T) mean {sT['mean']:.0f} sd {sT['sd']:.0f} max {sT['max']:.0f}; Pr[> x_T] {fmt(wilson(int(sT['gt_xT']), nT))}; (x_T - mean)/sd = {(36098785 - sT['mean']) / sT['sd']:.1f}")
            print(f"   T one attempt accepted {fmt(wilson(int(aT['accepted']), na))} (proved >= {BOUND['pT']:.4f}); max payload bits {int(aT['max_payload_bits'])} of 196608; max attempts used {int(aT['max_used'])}")
        if "S4" in rows:
            fails = n - int(c["completed"])
            ch = wilson(fails, n)
            print(f"   chain L2..T failure       {fmt(ch)}; plus rho_0 + rho_1 (proved) {ch[0] + BOUND['rho_0'] + BOUND['rho_1']:.4f} upper {ch[2] + BOUND['rho_0'] + BOUND['rho_1']:.4f}   proved B {BOUND['B']:.4f}")
            note("B (L2..T simulated + rho_0 + rho_1 proved)", ch[2] + BOUND["rho_0"] + BOUND["rho_1"], f.name)
    print("== fixed adversarial legal S_4, E(S_4) <= E*_4 (one sample = one L4 attempt)")
    for f in sorted(d.glob("s4_*.log")):
        l = [x for x in f.read_text().splitlines() if x.startswith("S4 E")]
        if not l:
            continue
        k = kv(l[0]); na = int(k["attempts"])
        adm = wilson(int(k["admitted"]), na)
        print(f"-- {f.name}: E {k['E']:.0f}; admitted {fmt(adm)} (proved >= {BOUND['p4']:.4f}); cap fail {fmt(wilson(int(k['cap_fail']), na))}; range fail {fmt(wilson(int(k['range_fail']), na))} (proved eps {BOUND['eps4']:.3e}); mean ||z||^2/(31E) {k['||z||^2/(31E)']:.5f}")
    print("== fixed adversarial legal S_T, E(S_T) <= x_T (one sample = one T attempt)")
    for f in sorted(d.glob("sT_*.log")):
        l = [x for x in f.read_text().splitlines() if x.startswith("ST E")]
        if not l:
            continue
        k = kv(l[0]); na = int(k["attempts"])
        print(f"-- {f.name}: E {k['E']:.0f}; accepted {fmt(wilson(int(k['accepted']), na))} (proved >= {BOUND['pT']:.4f}); max payload bits {int(k['max_payload_bits'])}; mean ||z||^2/(31E) {k['||z||^2/(31E)']:.5f}")
    print("== fixed adversarial legal S_4 -> first admitted L4 attempt -> one L5 attempt (one sample = one selected S_5 and one L5 attempt)")
    for f in sorted(d.glob("s45_*.log")):
        l = [x for x in f.read_text().splitlines() if x.startswith("s45 kind")]
        if not l:
            continue
        k = kv(l[0]); n = int(k["selected"])
        print(f"-- {f.name}: E(S_4) {k['E(S_4)']:.0f}; L4 exhausted {int(k['L4_exhausted'])} of {int(k['samples'])}; attempts per selection {k['L4_attempts'] / k['samples']:.3f}; Pr[E(S_5)>E*_5] {fmt(wilson(int(k['E5_gt_E5star']), n))} (proved {BOUND['T5_energy']:.3e}); L5 cap fail {fmt(wilson(int(k['L5_cap_fail']), n))}; even {fmt(wilson(int(k['L5_even_fail']), n))} (proved {BOUND['rbar_even']:.3e}); odd {fmt(wilson(int(k['L5_odd_fail']), n))} (proved {BOUND['odd']:.3e})")
    print("== largest upper confidence limit per quantity")
    for key, (v, name) in worst.items():
        print(f"   {key}: {v:.4e} ({name})")


if __name__ == "__main__":
    main()
