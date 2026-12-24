"""Module-SIS radii, lift bounds, query counts and verifier cost for variant F'.

Formulas are the paper's (refs/akita.txt):
  coefficient route  eta_A = 4 * omega * Delta_f              (line 5610, Theorem 10.31 at 5466)
  Delta_f            = (b_star - 1) * (b**delta - 1) / (b - 1)   (78), line 2745
  beta_fold          = (b_star / 2) * (b**delta - 1) / (b - 1)   (77), line 2737
  Euclidean route    eta_A^2 = 64 * Gamma^2 * S_max             Corollary 10.35(ii), line 5597; (182) at T
  lift bound         |I_t| * B_a * B_a' < q / 2                 (87), line 3081
The planner figures are read from planner/*.tsv, which this directory regenerates with
  w2_probe fixed | plan canonical (C* env) | published   at revision 999b59f.
Run: python3 -I sis_fprime.py > sis_fprime.log
"""

import math
import os
import re

Q = 2**32 - 99
GAMMA = 13  # verifier operator-norm filter threshold, planner/fixed.tsv line 1
HERE = os.path.dirname(os.path.abspath(__file__))

# level: (fold base log2, fold digits, b_star, challenge l1 mass omega, window low, window high)
# Windows from completeness.md Section 2.5; None = no response offset in F'.
LEVELS = {
    "L0": (3, 6, 8, 31 + 2 * 10, None),
    "L1": (4, 3, 16, 31, None),
    "L2": (4, 3, 16, 31, (-136, 119)),
    "L3": (5, 2, 32, 31, (-16, 15)),
    "L4": (6, 2, 64, 31, (-32, 31)),
    "L5": (6, 2, 64, 31, (-32, 31)),
}
PUBLISHED_LINF = {"L0": 53477172, "L1": 507780, "L2": 507780, "L3": 126852}
PUBLISHED_CAP = {"L4": 776026197, "L5": 1457283367, "T": 1135350370}
CSTAR_MUL = {"L4": 1.02, "L5": 4.0, "T": 1.3}
CSTAR_CAP = {"L4": 791546721, "L5": 5829133468, "T": 1475955481}
# A-matrix geometry: (n_A rank, m_A width, d_A) from the planner lines.
A_GEOM = {"L2": (10, 1024, 128), "L3": (8, 512, 128), "L4": (7, 256, 128), "L5": (8, 128, 128)}
SCAN = {"L0": 5242880, "L1": 524288, "L2": 1310720, "L3": 524288, "L4": 229376, "L5": 131072, "T": 131072}
LIMB_BLOCK = 4096  # LimbGram block_len at L4 and L5, security_published.txt lines 901-905, 1112-1116


def delta_f(lb, depth, b_star):
    b = 1 << lb
    return (b_star - 1) * (b**depth - 1) // (b - 1)


def beta_fold(lb, depth, b_star):
    b = 1 << lb
    return (b_star // 2) * (b**depth - 1) // (b - 1)


def interval(lb, depth):
    b = 1 << lb
    g = (b**depth - 1) // (b - 1)
    return -(b // 2) * g, (b // 2 - 1) * g


def planner_rows(name):
    path = os.path.join(HERE, "planner", name)
    rows = {}
    with open(path) as fh:
        for line in fh:
            m = re.match(r"sis\t(.+?)\t(linf|l2sq):(\S+)\trank=(\d+)\twidth=(\d+)\tbits=(\S+)", line)
            if m:
                rows[m.group(1)] = (m.group(2), m.group(3), int(m.group(4)), int(m.group(5)), float(m.group(6)))
            m = re.match(r"min_security_bits\t(\S+)\t(.+)", line)
            if m:
                rows["min"] = (float(m.group(1)), m.group(2).strip())
            m = re.match(r"proof_estimate_bytes\t(\d+)", line)
            if m:
                rows["bytes"] = int(m.group(1))
    return rows


LOC = {
    "L0": "root fold final group A",
    "L1": "recursive fold 0 final group A",
    "L2": "recursive fold 1 final group A",
    "L3": "recursive fold 2 final group A",
    "L4": "recursive fold 3 final group A",
    "L5": "recursive fold 4 final group A",
    "T": "terminal fold A",
}


def section_linf():
    print("## Coefficient-route A instances (eta = 4*omega*Delta_f)")
    print("level\tDelta_f\tbeta_fold\twindow\tF'_eta(shared offsets)\tpublished\tmatch\tCF1_eta(mismatched)\tCF2_eta(8*k1*Zinf single response)")
    for lv in ("L0", "L1", "L2", "L3"):
        lb, dep, bs, om, win = LEVELS[lv]
        df = delta_f(lb, dep, bs)
        eta = 4 * om * df
        width = (win[1] - win[0] + 1) if win else 1
        cf1 = 4 * om * (df + width - 1)
        lo, hi = interval(lb, dep)
        zinf = max(-lo + (win[1] if win else 0), hi - (win[0] if win else 0))
        cf2 = 8 * om * zinf
        assert eta == PUBLISHED_LINF[lv], lv
        print(f"{lv}\t{df}\t{beta_fold(lb, dep, bs)}\t{win}\t{eta}\t{PUBLISHED_LINF[lv]}\t{eta == PUBLISHED_LINF[lv]}\t{cf1}\t{cf2}")
    print()


def section_l2():
    cstar = planner_rows("cstar_plan.tsv")
    pub = planner_rows("published.tsv")
    print("## Euclidean-route A instances (eta^2 = 64*Gamma^2*S_max, Gamma = 13)")
    print("level\tcap\tcollision_exact\tlog2\ttable_key\tplanner_key\tplanner_bits\tmax_cap_for_key\tcap_margin")
    for lv in ("L4", "L5", "T"):
        for label, cap, rows in (("published", PUBLISHED_CAP[lv], pub), ("C*", CSTAR_CAP[lv], cstar)):
            coll = 64 * GAMMA * GAMMA * cap
            key = 1 << (coll - 1).bit_length()
            route, val, rank, width, bits = rows[LOC[lv]]
            planner_key = float(val.split("^")[1])
            assert route == "l2sq" and abs(planner_key - math.log2(key)) < 1e-9, (lv, label)
            max_cap = key // (64 * GAMMA * GAMMA)
            print(f"{lv} {label}\t{cap}\t{coll}\t{math.log2(coll):.3f}\t2^{int(math.log2(key))}\t2^{planner_key:.0f}\t{bits:.3f} (rank {rank}, width {width})\t{max_cap}\t{max_cap / cap - 1:+.4f}")
        assert CSTAR_CAP[lv] == math.ceil(PUBLISHED_CAP[lv] * CSTAR_MUL[lv])
    print(f"schedule minimum: published {pub['min']}, C* {cstar['min']}")
    print(f"planner bytes: published {pub['bytes']}, C* {cstar['bytes']} (+{cstar['bytes'] - pub['bytes']})")
    for lv in ("L0", "L1", "L2", "L3"):
        assert cstar[LOC[lv]] == pub[LOC[lv]], lv
    print("coefficient-route instances identical between published and C*: True")
    print()


def section_lift():
    print("## Lift bounds (87') for the shifted limb at L4, L5 (b = b_star = 64, delta_f = 2)")
    half = (Q - 1) // 2
    b0_plain, b1 = 32, 32
    b0_shift = 32 + 32 - 1  # yhat_0 in [-32,31], u in [-32,31]: |yhat_0 - u| <= 63
    for name, (x, y) in {"(0,0) shifted": (b0_shift, b0_shift), "(0,1) shifted": (b0_shift, b1), "(1,1)": (b1, b1), "(0,0) paper": (b0_plain, b0_plain)}.items():
        v = LIMB_BLOCK * x * y
        print(f"pair {name}\t|I_t|*B*B' = {v}\t< q/2 = {half}: {v < half}\tlog2 = {math.log2(v):.2f}")
    print(f"largest block_len for the shifted limb: {half // (b0_shift * b0_shift)}  (paper/code limb: {half // (b0_plain * b0_plain)})")
    print(f"code's claim bound block*(b/2)^2 = {LIMB_BLOCK * 32 * 32}; honest shifted p'_00 can reach {LIMB_BLOCK * 63 * 63}: the verifier bound must be updated")
    n_a = {"L4": 32768, "L5": 16384}
    for lv, n in n_a.items():
        udir = n * (32 + 64 * 32 + 32) ** 2
        print(f"{lv}: direct route U_dir' = {udir} >= q: {udir >= Q}  -> LimbGram, as published")
    print(f"L5 C* cap {CSTAR_CAP['L5']} > q: {CSTAR_CAP['L5'] > Q}; allowed on LimbGram (E_resp is a u128, Lemma 6.3's S_max < q applies only to Direct)")
    print()


def section_cost():
    print("## Response-offset verifier cost (per verification)")
    print("level\tN_A=m_A*d_A\tdraws\tXOF_bytes\trealization_b_macs\trealization_a_macs\tscan\tb/scan\ta/scan")
    tot = {"n": 0, "b": 0, "a": 0}
    for lv in ("L2", "L3", "L4", "L5"):
        n_a, m_a, d_a = A_GEOM[lv]
        n = m_a * d_a
        norm_extra = n if lv in ("L4", "L5") else 0  # o~(r_virt) for the shifted limb
        mac_b = n + norm_extra  # u~(r2) plus o~(r_virt), one E x K mac per offset coordinate each
        mac_a = n_a * m_a * d_a + 2 * n + norm_extra  # explicit -A u target: one pass over A plus kernels
        tot["n"] += n
        tot["b"] += mac_b
        tot["a"] += mac_a
        print(f"{lv}\t{n}\t{n}\t{4 * n}\t{mac_b}\t{mac_a}\t{SCAN[lv]}\t{mac_b / SCAN[lv]:.3f}\t{mac_a / SCAN[lv]:.3f}")
    scan_total = sum(SCAN.values())
    print(f"total\t{tot['n']}\t{tot['n']}\t{4 * tot['n']}\t{tot['b']}\t{tot['a']}\t{scan_total}\t{tot['b'] / scan_total:.3f}\t{tot['a'] / scan_total:.3f}")
    print("eq tables over the response plane-0 addresses add at most one E x E product per coordinate in realization (b)")
    print("variant Q offsets (soundness/cost.log): 619,520 draws, 945,280 E x K macs; F' total draws:", 619520 + tot["n"])
    print("proof bytes added by F' over C*: 0 (offsets recomputed; shifted limbs keep N_pair and the virtual evaluations)")
    print()


def section_queries():
    print("## Honest H_FS query counts (S2, line 4011)")
    pow_probes = 2**19  # per search, completeness.md Section 2.6
    once = 498
    base_attempts = 7 * 4096
    p_attempts = 4096 * (1 + 6 * 4096)
    base = (base_attempts + once) * pow_probes
    pol = (p_attempts + 4096 * once) * pow_probes
    print(f"first-admitted rule: {base_attempts} attempts, {base_attempts + once} searches, <= 2^{math.log2(base):.2f} PoW hashes")
    print(f"policy P: {p_attempts} attempts, {p_attempts + 4096 * once} searches, <= 2^{math.log2(pol):.2f} PoW hashes")
    print(f"increase: {math.log2(pol) - math.log2(base):.2f} bits; lambda_eff drop if Q_max is pinned to the honest count: same")
    print()


if __name__ == "__main__":
    section_linf()
    section_l2()
    section_lift()
    section_cost()
    section_queries()
