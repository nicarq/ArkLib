#!/usr/bin/env python3
"""Proof-size and Module-SIS arithmetic for F' at C1 (worker s14-size-security).

Usage: python3 -B size_security.py > size_security.log
Reads ../../budget/budget.py for the exact digit laws (import only, nothing is written there).
"""
import sys, os, math
from fractions import Fraction as F
from math import isqrt, log2, pi, e, sqrt, erf, exp

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "budget"))
import budget as B

Q = 2**32 - 99
CAP_PUB = {"L4": 776026197, "L5": 1457283367, "T": 1135350370}
CAP_C1 = {"L4": 776026197, "L5": 1603011704, "T": 1135350370}

print("== 1. Three sizes")
NZ, RICE_K, CAP_T = 16384, 8, CAP_C1["T"]
sum_abs = isqrt(NZ * CAP_T)
quot = (2 * sum_abs) >> RICE_K
fixed_bits = NZ * (RICE_K + 1)
payload_planner = (fixed_bits + quot + 7) // 8
payload_wire = 24576
stage = dict(root=3456, rec=[3744, 4176, 5712, 7584, 5824], terminal_direct=41704, terminal_response=41144, nonce_max=1031)
estimate = stage["root"] + sum(stage["rec"]) + stage["terminal_direct"] + stage["nonce_max"]
fixed = estimate - payload_planner - stage["nonce_max"]
bound = fixed + payload_wire + stage["nonce_max"]
print(f"isqrt(Nz*cap_T)={sum_abs} quotient_bits<={quot} fixed_bits={fixed_bits} planner_payload_bytes={payload_planner}")
print(f"planner estimate={estimate} fixed sections={fixed} parser bound={bound} bound-estimate={bound-estimate}=24576-{payload_planner}")
assert (estimate, bound, payload_planner, fixed) == (73231, 75163, 22644, 49556)
run_atoms, run_len_word, run_payload, run_total = 70255, 4, 20703, 70776
run_fixed = run_atoms - run_payload + run_len_word
run_nonce = run_total - run_atoms - run_len_word
print(f"real run: fixed={run_fixed} payload={run_payload} nonce bytes={run_nonce} total={run_fixed+run_payload+run_nonce}")
assert run_fixed == fixed and run_nonce == 517
print(f"gap estimate-run={estimate-run_total} = payload {payload_planner-run_payload} + nonce {stage['nonce_max']-run_nonce}")
pow_sites = {1: 16, 2: 288, 3: 184, 4: 2, 5: 7, 6: 1, 8: 4, 10: 1, 12: 2}
assert sum(pow_sites.values()) == 505
def leb(bits): return (bits + 6) // 7
nonce_max = sum(n * leb(g + 7) for g, n in pow_sites.items()) + 7 * leb(12)
exp_pow = sum(n * (1 + (1 - 2.0**-g) ** 128 + (1 - 2.0**-g) ** 16384) for g, n in pow_sites.items())
print(f"nonce max from widths={nonce_max}; expected proof-of-work nonce bytes={exp_pow:.3f}; plus 7 fold nonces of 1 byte = {exp_pow+7:.3f}")
assert nonce_max == 1031

print("== 2. Rice payload law")
def quotient(n):
    u = 2 * n if n >= 0 else -2 * n - 1
    return u >> RICE_K
def exp_quot_normal(var):
    s = sqrt(var); tot = 0.0
    lim = int(12 * s) + 2
    cdf = lambda x: 0.5 * (1 + erf(x / (s * sqrt(2))))
    for n in range(-lim, lim + 1):
        qn = quotient(n)
        if qn: tot += qn * (cdf(n + 0.5) - cdf(n - 0.5))
    return tot
e2_64 = F(64 * 64 + 2, 12)
mean_f, var_f, laws = B.field_stats(64, 6)
dig2 = [F(sum(v * v * c for v, c in law.items()), sum(law.values())) for law in laws]
print("uniform base-64 digit mean square", float(e2_64), "; Z_q digit mean squares", [round(float(x), 4) for x in dig2])
LAM = F(31, 128); W1 = 224
def payload(top2, zero_rows=True, label=""):
    """Mean payload for per-ring top-digit mean square top2; rows 0,1 response, rows 2..4 field (L1, L4, L5, L10)."""
    bits = 0.0; energy = F(0); zt = F(0)
    for p in range(128):
        en = F(0)
        for r in range(2):
            en += W1 * (e2_64 if p % 2 == 0 else top2)
        for r in range(2, 5):
            cell = 128 * r + p
            if cell >= 634: continue
            en += W1 * dig2[(cell - 256) % 6]
        energy += en
        var = float(LAM * en)
        zt += 128 * LAM * en
        bits += 128 * (RICE_K + 1 + exp_quot_normal(var))
    by = bits / 8
    print(f"{label}: E(S_T)={float(energy):,.0f} E|z_T|^2={float(zt):,.0f} ({float(zt)/CAP_T:.4f} of cap_T) mean payload={by:,.1f} bytes")
    return by, float(energy)
# top digit of the L5 response: mean square = sigma^2/4096 + c, sigma^2 = |z_5|^2/16384
def top2_of(norm5, c): return F(norm5, 16384 * 4096) + c
rows = []
for name, norm5, c in [
    ("unedited, |z_5|^2 = 31*44,380,400 (measured S_5), top = z/64 with +(-1/12)", 31 * 44380400, F(-1, 12)),
    ("F', same |z_5|^2, top bound +1/4 (Lean sum_top_sq_le)", 31 * 44380400, F(1, 4)),
    ("F', |z_5|^2 at published L5 cap, +1/4", CAP_PUB["L5"], F(1, 4)),
    ("F', |z_5|^2 at C1 L5 cap, +1/4 (largest admitted)", CAP_C1["L5"], F(1, 4)),
]:
    rows.append(payload(top2_of(norm5, c), label=name))
print(f"spread of the four means: {max(r[0] for r in rows)-min(r[0] for r in rows):.1f} bytes; observed run payload {run_payload}")
homog = (NZ * (RICE_K + 1 + exp_quot_normal(31 * rows[0][1] / NZ))) / 8
print(f"same energy spread evenly over coordinates would give {homog:,.1f} bytes (Jensen upper comparison)")
print(f"hard bound for any z_T with |z_T|^2 <= cap_T: {payload_planner} bytes; wire budget {payload_wire}")
worst_c1 = fixed + payload_planner + stage["nonce_max"]
print(f"F' at C1: worst case {worst_c1}; expected about {fixed + exp_pow + 7 + rows[1][0]:,.0f} to {fixed + exp_pow + 7 + rows[3][0]:,.0f}")

print("== 3. Module-SIS")
def delta(beta):
    return (beta / (2 * pi * e) * (pi * beta) ** (1 / beta)) ** (1 / (2 * (beta - 1)))
def euclid_bits(rank, width, d_ring, l2sq):
    n, m = rank * d_ring, width * d_ring
    lq, lb = log2(Q), 0.5 * log2(l2sq)
    assert l2sq < Q * Q
    ld = lb * lb / (4 * n * lq)
    d = min(int(sqrt(n * lq / ld)), m)
    ld = (lb - n / d * lq) / (d - 1)
    target = 2**ld
    lo, hi = 40, 1 << 16
    while lo < hi:
        mid = (lo + hi) // 2
        if delta(mid) <= target + 1e-13: hi = mid
        else: lo = mid + 1
    return lo, d, 0.265 * lo
G2 = 64 * 13 * 13
for name, rank, width, cap_pub, cap_c1, key in [
    ("L4 fold-3 A", 7, 256, CAP_PUB["L4"], CAP_C1["L4"], 2**43),
    ("L5 fold-4 A", 8, 128, CAP_PUB["L5"], CAP_C1["L5"], 2**44),
    ("T terminal A", 8, 128, CAP_PUB["T"], CAP_C1["T"], 2**44),
]:
    r_pub, r_c1 = G2 * cap_pub, G2 * cap_c1
    assert r_c1 <= key
    bk, dk, bitsk = euclid_bits(rank, width, 128, key)
    bc, dc, bitsc = euclid_bits(rank, width, 128, r_c1)
    print(f"{name}: radius^2 published 2^{log2(r_pub):.4f}, C1 {r_c1} = 2^{log2(r_c1):.4f}, key 2^{log2(key):.0f}; room {100*(1-r_c1/key):.3f}%; "
          f"at key: beta={bk} d={dk} bits={bitsk:.3f}; at exact C1 radius: beta={bc} bits={bitsc:.3f}; max cap in key {key//G2}")
print("L5 single-response figure if the leaf did not subtract o (not used by any instance):",
      f"2^{log2(G2*(sqrt(CAP_C1['L5'])+32*sqrt(16384))**2):.3f}")
for name, omega, b, depth, want in [("L0 root A", 31 + 2 * 10, 8, 6, 53477172), ("L1 fold-0 A", 31, 16, 3, 507780), ("L2 fold-1 A", 31, 16, 3, 507780), ("L3 fold-2 A", 31, 32, 2, 126852)]:
    dcert = b**depth - 1
    lo, hi = -(b // 2) * (b**depth - 1) // (b - 1), (b // 2 - 1) * (b**depth - 1) // (b - 1)
    assert hi - lo == dcert and 4 * omega * dcert == want
    print(f"{name}: interval [{lo},{hi}], difference envelope {dcert}, radius 4*{omega}*{dcert} = {want}")
print("with different offsets on the two siblings the envelope would be Delta+|W|-1:",
      4 * 31 * (4095 + 256 - 1), "at L2 and", 4 * 31 * (1023 + 32 - 1), "at L3 (excluded by keying o at F_h)")
print("0.265*638 =", 0.265 * 638, "; 0.265*656 =", 0.265 * 656, "; 0.265*739 =", 0.265 * 739)
