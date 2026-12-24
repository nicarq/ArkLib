#!/usr/bin/env python3
"""Numeric facts of completeness-final.md: acceptance carry conditions, H_F per message,
proof-of-work exhaustion, the corrected term table (W4), the offset-derivation terms of
soundness-final.md E0 (capped Z_q sampler, digest collisions) and the final epsilon.

Usage: python3 -I final.py > final.log

Inputs, read only: offset/completeness-v2/v2.log (the C1 terms, rounded up on a 1e-12 grid)
and offset/completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv (the C1 plan at revision 999b59f0).
Exact integer and Fraction arithmetic. Floats appear only in printed log2 values, each next to
the exact inequality it summarizes.
"""
import math
from decimal import Decimal, getcontext
import re
import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OFF = HERE.parent
V2LOG = OFF / "completeness-v2" / "v2.log"
PLAN = OFF / "completeness-v2" / "planner" / "L4x1_L5x1.1_Tx1.tsv"
PUBLISHED_PLAN = OFF / "completeness-v2" / "planner" / "L4x1_L5x1_Tx1.tsv"

Q = 2**32 - 99
HALFQ = Q // 2
N_ROOT = 256
N_TRY = 4096
ONCE = 498
FOLD_RESPONSE_NONCE_BITS = 12
GRINDING_NONCE_SLACK_BITS = 7
MAX_GRINDING_BITS = 57
MASK_WEIGHT = 31
FAILS = []


def check(ok, msg):
    print(("PASS " if ok else "FAIL ") + msg)
    if not ok:
        FAILS.append(msg)


def reach(b, depth):
    """(M, T) of (147) and paper line 1397: balanced base-b digits span [-M, T]."""
    s = (b**depth - 1) // (b - 1)
    return (b // 2) * s, (b // 2 - 1) * s


def lift_threshold_paper(b, depth):
    """Paper line 1403: T := min(T_k, floor(q/2))."""
    return min(reach(b, depth)[1], HALFQ)


def lift_threshold_code(b, depth):
    """akita-algebra decomposition.rs:16-32, decompose_centering_threshold."""
    field_bits = Q.bit_length()
    if depth * (b.bit_length() - 1) == field_bits:
        return min(reach(b, depth)[1], HALFQ)
    return HALFQ


def parse_plan(path):
    rows = {}
    for line in path.read_text().splitlines():
        parts = line.split("\t")
        if parts and parts[0] in ("L0", "L1", "L2", "L3", "L4", "L5", "T"):
            kv = {}
            for p in parts[1:]:
                if "=" in p:
                    k, v = p.split("=", 1)
                    kv[k] = v
            rows[parts[0]] = kv
    return rows


def base_depth(s):
    m = re.fullmatch(r"base2\^(\d+)x(\d+)", s)
    return 2 ** int(m.group(1)), int(m.group(2))


def cap_of(route):
    m = re.search(r"cap=(\d+)", route)
    return int(m.group(1)) if m else None


def part_a_windows(plan):
    print("## A. Carry conditions of the honest decompositions (acceptance, Section 3.3)")
    print(f"q = {Q}, floor(q/2) = {HALFQ}")
    # Field decompositions x + u mod q (variant Q) at every opening base, and the binary chains.
    seen = set()
    for lev in ("L0", "L1", "L2", "L3", "L4", "L5"):
        seen.add(base_depth(plan[lev]["open"]))
    seen.add((2, 32))
    for b, depth in sorted(seen):
        M, T = reach(b, depth)
        tp, tc = lift_threshold_paper(b, depth), lift_threshold_code(b, depth)
        lo, hi = tp - Q + 1, tp
        check(depth == math.ceil(math.log2(Q) / math.log2(b)) or b == 2,
              f"base {b} depth {depth}: depth = ceil(log_b q)" if b != 2 else
              "binary depth 32 = bit length of q")
        check(b**depth >= Q, f"base {b} depth {depth}: b^depth = 2^{math.log2(b**depth):.0f} >= q")
        check(tp == tc, f"base {b} depth {depth}: paper lift threshold (line 1403) = code threshold "
                        f"(decomposition.rs:16-32) = {tp}")
        check(-M <= lo and hi <= T,
              f"base {b} depth {depth}: every canonical residue lifts into [{lo}, {hi}] "
              f"inside the digit span [{-M}, {T}], so no carry is dropped")
    # Response decompositions y = z + o (F') at L2 to L5 and z at L0, L1.
    windows = {"L2": (-136, 119), "L3": (-16, 15), "L4": (-32, 31), "L5": (-32, 31)}
    prev_base = {"L2": 16, "L3": 16, "L4": 32, "L5": 64, "T": 64}
    rows = {"L2": 30, "L3": 12, "L4": 8, "L5": 7, "T": 5}
    for lev in ("L0", "L1", "L2", "L3", "L4", "L5"):
        kv = plan[lev]
        b, depth = base_depth(kv["fold"])
        lo, hi = map(int, kv["interval"].strip("[]").split(","))
        M, T = reach(b, depth)
        check((lo, hi) == (-M, T), f"{lev}: admitted interval [{lo}, {hi}] = [-M, T] of (147) "
                                   f"for base {b}, depth {depth}")
        if lev in windows:
            ob, od = base_depth(kv["open"])
            check(b == ob, f"{lev}: response base {b} = opening base {ob} = b* of w^(h+1)")
            wlo, whi = windows[lev]
            span = whi - wlo + 1
            image = [(byte % span) + wlo for byte in range(256)]
            check(256 % span == 0 and all(image.count(v) == 256 // span for v in range(wlo, whi + 1)),
                  f"{lev}: byte sampler of soundness-final E0, (b mod {span}) + ({wlo}), hits every value of "
                  f"[{wlo}, {whi}] from exactly {256 // span} of the 256 byte values, so the window offset is exactly uniform")
            zmax = rows[lev] * MASK_WEIGHT * prev_base[lev]
            check(zmax + max(-wlo, whi) < 2**31 and zmax < HALFQ,
                  f"{lev}: |z| <= {rows[lev]}*31*{prev_base[lev]} = {zmax}, so z and y = z + o fit "
                  f"i32 (finalize.rs:769 input) and z is its own centered lift mod q")
    zT = rows["T"] * MASK_WEIGHT * prev_base["T"]
    check(zT < 2**15, f"T: |z_T| <= 5*31*64 = {zT} < 2^15, the i16 fit (completeness.md Lemma 7.8)")


def part_b_norm(plan, published):
    print("\n## B. Shifted norm check at L4 and L5 (acceptance, Section 3.7)")
    for lev in ("L4", "L5"):
        b, depth = base_depth(plan[lev]["fold"])
        o_lo, o_hi = -b // 2, b // 2 - 1
        bp0 = max(abs(d - o) for d in (-b // 2, b // 2 - 1) for o in (o_lo, o_hi))
        bp1 = b // 2
        block = 4096
        bounds = {"(0,0)": block * bp0 * bp0, "(0,1)": block * bp0 * bp1, "(1,1)": block * bp1 * bp1}
        check(bp0 == 63 and bp1 == 32, f"{lev}: B'_0 = max|d - o| = {bp0}, B'_1 = {bp1}")
        check(all(v < F(Q, 2) for v in bounds.values()),
              f"{lev}: |I_t| B'_a B'_a' < q/2 for block {block}: {bounds}; honest claims lift to "
              f"their integer values (87')")
        largest_block = (Q // 2) // (bp0 * bp0)
        check(block <= largest_block, f"{lev}: block {block} <= {largest_block}, the largest "
                                      f"block that (87') allows with B'_0 = 63 (R7)")
        old = block * (b // 2) ** 2
        check(bounds["(0,0)"] > old, f"{lev}: honest p'_(t,0,0) may reach {bounds['(0,0)']} > "
                                     f"{old} = block*(b/2)^2, the unshifted per-claim bound, so R7 is needed")
        cap = cap_of(plan[lev]["A_route"])
        cap_pub = cap_of(published[lev]["A_route"])
        check(cap.bit_length() == cap_pub.bit_length(),
              f"{lev}: E_resp <= S_max = {cap} has width {cap.bit_length()} bits, the published "
                    f"width ({cap_pub}: {cap_pub.bit_length()} bits)")
    cap_t = cap_of(plan["T"]["A_route"])
    print(f"T cap {cap_t}: the terminal checks the clear z_T, no lift")


def part_c_nonces():
    print("\n## C. Nonce widths and proof-of-work exhaustion (acceptance, Section 3.10; Section 6.4)")
    check(N_ROOT <= 2**FOLD_RESPONSE_NONCE_BITS and N_TRY == 2**FOLD_RESPONSE_NONCE_BITS,
          f"P_256 nonces: L0 in [0, {N_ROOT}), L1 to T in [0, {N_TRY}); both fit the "
          f"{FOLD_RESPONSE_NONCE_BITS}-bit width checked by replay.rs:589-595")
    worst = None
    for g in range(1, MAX_GRINDING_BITS + 1):
        # (1 - 2^-g)^(2^(g+7)) <= exp(-2^(g+7) * 2^-g) = e^-128, from 1 - x <= e^-x.
        n = 2 ** (g + GRINDING_NONCE_SLACK_BITS)
        log_fail = n * math.log1p(-(2.0 ** -g))
        worst = log_fail if worst is None else max(worst, log_fail)
    check(worst <= -128.0, f"every target g in 1..57 with 2^(g+7) counters fails with probability "
                           f"<= e^{worst:.4f} <= e^-128 (exact bound: 1 - x <= e^-x)")
    searches = N_ROOT * (1 + 6 * N_TRY + ONCE)
    print(f"searches = 256 * (1 + 6*4096 + 498) = {searches:,}; eps_pow <= {searches:,} e^-128 "
          f"= 2^{math.log2(searches) - 128 / math.log(2):.3f}")
    return searches


def pool_k(n_cand_base, R=25):
    """jolt-transcript challenge.rs:162-187 (pool_bytes): least k with (k+1)(R - L) >= 161, L = ceil(log2(len+k))."""
    k = 0
    while True:
        B = n_cand_base + k
        L = (B - 1).bit_length()
        margin = R - L
        if margin <= 0:
            return None
        if (k + 1) * margin >= 161:
            return k, B, L
        k += 1


def part_d_hf():
    print("\n## D. H_F per message: the rejection pool of the field-challenge codec (Sections 6.1 and 6.2)")
    R = 32 - (99 - 1).bit_length()
    check(R == 25, "Prime32Offset99: rho = 99/2^32 <= 2^-R with R = 32 - ceil(log2 99) = 25")
    rho = F(99, 2**32)
    exact_ok, sample = True, []
    for length in (1, 2, 3, 4, 8, 16, 64, 256, 1024, 4096, 16384, 65536, 2**20):
        base = 4 * length  # FpExt4: one base pool of len*DEGREE coordinates
        k, B, L = pool_k(base, R)
        bound = comb(B, k + 1) * rho ** (k + 1)
        ok = bound <= F(1, 2**161)
        exact_ok &= ok
        sample.append(f"len {length}: k {k}, pool {B}, log2 C(B,k+1) rho^(k+1) = "
                      f"{math.log2(comb(B, k + 1)) + (k + 1) * math.log2(99 / 2**32):.1f}")
    for s in sample:
        print("   " + s)
    check(exact_ok, "for every sampled message length, Pr[fail] <= C(B,k+1) rho^(k+1) <= 2^-161 (exact)")
    print("   general case: C(B,k+1) rho^(k+1) <= (B rho)^(k+1) <= 2^((L-R)(k+1)) <= 2^-161 by the pool rule")
    max_bytes = 2**24
    max_cand = max_bytes // 4
    L_max = (max_cand - 1).bit_length()
    check(R - L_max >= 3,
          f"MAX_CHALLENGE_BYTES = 2^24 (challenge.rs:153) allows at most 2^22 four-byte candidates, so R - L >= {R - L_max} "
          f"> 0 and the pool rule always terminates with Pr[fail] <= 2^-161")
    big = pool_k(max_cand - 200, R)
    check(big is not None and comb(big[1], big[0] + 1) * rho ** (big[0] + 1) <= F(1, 2**161),
          f"largest admissible message: base pool {max_cand - 200}, k {big[0]}, bound <= 2^-161 (exact)")
    limit = 2**32 - 1
    print(f"   message count: every production field challenge is one grinded_ext_challenges call, which consumes one "
          f"plan entry (replay.rs:42-55, 116-129, 212-221); a plan has < u32::MAX = {limit} expanded entries "
          f"(akita-params transcript_grinding.rs:33-36, 855-861). So M_0 + M_1 <= 2^32 - 1 on one transcript.")


def part_e_terms():
    print("\n## E. Corrected term table for C1 (W4, Section 7): every row rounded up on the 1e-12 grid")
    text = V2LOG.read_text()
    block = text.split("## Configuration C1 (main)")[1].split("## Configuration")[0]
    terms = []
    for line in block.splitlines():
        m = re.match(r"\s+(\w+)\s+([0-9.]+)\s+\(", line)
        if m:
            terms.append((m.group(1), F(m.group(2))))
    check(len(terms) == 12, f"read {len(terms)} C1 terms from v2.log")
    total = sum(v for _, v in terms)
    for name, v in terms:
        print(f"   {name:8s} {float(v):.12f}")
    print(f"   sum      {float(total):.12f}")
    check(total == F("0.451487605665"), "B <= 0.451487605665 exactly (sum of the printed upper bounds)")
    check(total <= F("0.451487606"), "the v2 headline B <= 0.451487606 holds")
    delta_row = dict(terms)["delta"]
    eps_z_chain = F(94, Q**4)
    m1_max = (delta_row - eps_z_chain) * 2**161
    print(f"   the delta row 1e-12 covers 94/q^4 + M_1 2^-161 for every M_1 <= 2^{math.log2(m1_max):.2f}")
    return total


E_SITE = {"L0": 262_144 + 256 + 128, "L1": 56_320 + 256 + 128, "L2": 3_840 + 256 + 128,
          "L3": 1_536 + 256 + 128, "L4": 1_024, "L5": 896}
T_SITE = {"L1": 225_280 + 1_024 + 128, "L2": 38_400 + 256 + 128, "L3": 12_288 + 256 + 128,
          "L4": 7_168, "L5": 7_168}
RESP_SITE = {"L2": 131_072, "L3": 65_536, "L4": 32_768, "L5": 16_384}
ND_CITED_LOG2 = 42


def part_f_offsets():
    print("\n## F. Offset derivation of soundness-final.md E0 and E1: capped sampler and digest collisions (Section 1.4)")
    rho = F(99, 2**32)
    rho8 = rho**8
    print(f"rho = 99/2^32; rho^8 = 2^{8 * math.log2(99 / 2**32):.3f}")
    first_accept = sum(rho ** (i - 1) * F(1, 2**32) for i in range(1, 9))
    check(first_accept == (1 - rho8) / Q,
          "capped sampler: Pr[some word among the first 8 is below q and the first such equals x] = (1 - rho^8)/q "
          "for every x in Z_q (exact)")
    check(first_accept + rho8 / Q == F(1, Q),
          "replacing the fallback by a fresh uniform value gives exactly 1/q per value (the ideal sampler of Lemma 1.1)")
    tv = rho8 * F(Q - 99, Q)
    check(tv <= rho8, f"total variation of one capped draw from uniform = rho^8 (q - 99)/q <= rho^8 "
                      f"= 2^{math.log2(tv.numerator) - math.log2(tv.denominator):.3f}")
    inner = sum(E_SITE.values()) + sum(T_SITE.values())
    check(inner == 619_520, f"E1 table: {inner:,} inner Z_q offsets per verification (soundness-final.md E1: 619,520)")
    check(sum(RESP_SITE.values()) == 245_760, "E1 table: 245,760 response offsets per verification")
    per_phase = sum(v for k, v in E_SITE.items() if k != "L0") + sum(T_SITE.values())
    draws = E_SITE["L0"] + N_ROOT * per_phase
    print(f"Z_q draws of P_256: E_0 once in Y_0 ({E_SITE['L0']:,}) + 256 phases x {per_phase:,} (E_1..E_5 once per "
          f"phase, T_1..T_5 for the kept attempt only, K4) = {draws:,} = 2^{math.log2(draws):.4f}")
    eps_samp = draws * rho8
    print(f"eps_samp <= {draws:,} rho^8 = 2^{math.log2(eps_samp.numerator) - math.log2(eps_samp.denominator):.3f}")
    clone_steps = 2 * N_ROOT * (1 + 6 * N_TRY)
    print(f"preview digest steps (attempt nonce and accepted counter): 2 x 256 x (1 + 6 x 4096) = {clone_steps:,} "
          f"= 2^{math.log2(clone_steps):.3f}")
    nd = 2**ND_CITED_LOG2
    eps_coll = F(nd * nd, 2**257)
    check(F(nd * (nd - 1), 2) / 2**256 <= eps_coll,
          f"C(N_d, 2)/2^256 <= N_d^2/2^257 = 2^{2 * ND_CITED_LOG2 - 257} at the cited N_d <= 2^{ND_CITED_LOG2}")
    return eps_samp, eps_coll


def part_g_eps(B, searches, eps_samp, eps_coll):
    print("\n## G. Final epsilon (Section 8)")
    lB = math.log2(B.numerator) - math.log2(B.denominator)
    lB256 = 256 * lB
    lpow = math.log2(searches) - 128 / math.log(2)
    lz = math.log2(94) - 4 * math.log2(Q)
    lsamp = math.log2(eps_samp.numerator) - math.log2(eps_samp.denominator)
    lcoll = math.log2(eps_coll.numerator) - math.log2(eps_coll.denominator)
    print(f"log2 B^256 = {lB256:.3f}; log2 eps_pow = {lpow:.3f}; log2 eps_samp = {lsamp:.3f}; "
          f"log2 eps_coll = {lcoll:.3f}; log2 eps_Z(v2 charge) = {lz:.3f}")

    def total(log_terms):
        return math.log2(sum(2.0 ** t for t in log_terms))

    for label, m0 in (("2^20 (v2 count, not established)", 20.0), ("2^32 (plan limit, established from code)", 32.0),
                      ("2^39.5", 39.5)):
        e = total([lB256, lpow, m0 - 161, lsamp, lcoll])
        e_v2 = total([lB256, lpow, lz, m0 - 161, lsamp, lcoll])
        print(f"M_0 = {label}: eps = B^256 + eps_pow + M_0 2^-161 + eps_samp + eps_coll = 2^{e:.6f}; "
              f"with the v2 pre-loop Z charge 2^{e_v2:.6f}")
    getcontext().prec = 80
    up = 1 + Decimal(10) ** -60
    exp128_up = Decimal(-128).exp() * up
    b256 = Decimal(B.numerator) ** 256 / Decimal(B.denominator) ** 256 * up
    samp = Decimal(eps_samp.numerator) / Decimal(eps_samp.denominator) * up
    coll = Decimal(eps_coll.numerator) / Decimal(eps_coll.denominator)
    base = b256 + Decimal(searches) * exp128_up + Decimal(2**32 - 1) / Decimal(2) ** 161
    eps_exact = base + samp + coll
    check(eps_exact < Decimal(1) / Decimal(2) ** 129,
          "B^256 + 6,419,200 e^-128 + (2^32 - 1) 2^-161 + eps_samp + 2^-173 < 2^-129 "
          "(80-digit decimal with upward factors)")
    margin = Decimal(1) / Decimal(2) ** 129 - base - samp
    nd_max = (margin * Decimal(2) ** 257).sqrt()
    check(nd_max > Decimal(2) ** 47,
          f"the 2^-129 headline holds for every digest count N_d <= 2^47 (it needs N_d^2/2^257 < margin, "
          f"N_d < 2^{math.log2(float(nd_max)):.3f})")
    e32 = total([lB256, lpow, 32.0 - 161, lsamp, lcoll])
    check(e32 < -128.999, f"headline: eps < 2^-128.999 at M_0 <= 2^32 (value 2^{e32:.7f})")
    e20 = total([lB256, lpow, -141.0, lsamp, lcoll])
    check(e20 < -140.999, f"with the unestablished count M_0 <= 2^20: eps < 2^-140.999 (value 2^{e20:.7f})")
    e395 = total([lB256, lpow, 39.5 - 161, lsamp, lcoll])
    check(e395 < -121.4454,
          f"without the vacuous pre-root Z charge, the v2 headline 2^-121.4454 holds for every M_0 <= 2^39.5 "
          f"(value 2^{e395:.4f})")
    e_v2_20 = total([lB256, lpow, lz, -141.0])
    check(e_v2_20 < -121.4454, f"v2 accounting reproduced: 2^{e_v2_20:.6f} < 2^-121.4454")


def main():
    plan = parse_plan(PLAN)
    published = parse_plan(PUBLISHED_PLAN)
    part_a_windows(plan)
    part_b_norm(plan, published)
    searches = part_c_nonces()
    part_d_hf()
    B = part_e_terms()
    eps_samp, eps_coll = part_f_offsets()
    part_g_eps(B, searches, eps_samp, eps_coll)
    print("\nall checks passed" if not FAILS else f"\n{len(FAILS)} FAILED")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
