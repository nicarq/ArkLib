#!/usr/bin/env python3
"""Numeric facts of completeness-final.md: acceptance carry conditions, H_F per message,
proof-of-work exhaustion, the corrected term table (W4), the offset-derivation terms of
soundness-final.md E0 (capped Z_q sampler, digest collisions), the final epsilon, and the figures of
the adaptive-request section 8.2.

Usage: python3 -I final.py > final.log

Inputs, read only: offset/completeness-v2/v2.log (the C1 terms, rounded up on a 1e-12 grid),
offset/completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv (the C1 plan, from revision 999b59f0 plus the archived
patch pricing/planner-probe.patch), offset/fixes-final/code_facts.py (the live and preview digest count of
Lemma 1.2) and offset/swarm/s12-codec-plan/plan_C1.log (the proof-of-work targets of the C1 plan, a run).
Exact integer and Fraction arithmetic. Every printed "<= 2^x" in parts C, F and G is certified: x is on a
decimal grid and the inequality is checked against a rational lower bound of 2^x (pow2_lo), so the printed
exponent is rounded up, never to nearest. Floats appear only as starting guesses for those grid values
and in the informational prints of parts A and D, each next to the exact inequality it summarizes.
"""
import importlib.util
import math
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
CODE_FACTS = OFF / "fixes-final" / "code_facts.py"
PLAN_RUNS = OFF / "swarm" / "s12-codec-plan" / "plan_C1.log"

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


FIXED = 2**400
SERIES_TERMS = 100


def ln2_enclosure():
    """ln 2 = sum_{k>=1} 1/(k 2^k); the tail after n terms is at most 1/((n + 1) 2^n)."""
    n = 450
    partial = sum(F(1, k * 2**k) for k in range(1, n + 1))
    lo = F(math.floor(partial * FIXED), FIXED)
    hi = F(math.floor((partial + F(1, (n + 1) * 2**n)) * FIXED) + 1, FIXED)
    return lo, hi


LN2_LO, LN2_HI = ln2_enclosure()


def exp_lo(y):
    """Lower bound of e^y for a rational y >= 0: a partial sum of the series."""
    assert y >= 0
    term, total = F(1), F(1)
    for k in range(1, SERIES_TERMS + 1):
        term = term * y / k
        total += term
    return F(math.floor(total * FIXED), FIXED)


def exp_hi(y):
    """Upper bound of e^y for a rational 0 <= y <= 1: partial sum plus the geometric remainder bound."""
    assert 0 <= y <= 1
    term, total = F(1), F(1)
    for k in range(1, SERIES_TERMS + 1):
        term = term * y / k
        total += term
    remainder = term * y / (SERIES_TERMS + 1) * F(SERIES_TERMS + 2, SERIES_TERMS + 2 - y)
    return F(math.floor((total + remainder) * FIXED) + 1, FIXED)


def pow2_lo(e):
    """Rational lower bound of 2^e for a rational e."""
    n = math.floor(e)
    return exp_lo((e - n) * LN2_LO) * F(2) ** n


def pow2_hi(e):
    """Rational upper bound of 2^e for a rational e."""
    n = math.floor(e)
    return exp_hi((e - n) * LN2_HI) * F(2) ** n


def float_log2(x):
    return math.log2(x.numerator) - math.log2(x.denominator)


def grid(m, digits):
    sign = "-" if m < 0 else ""
    whole, frac = divmod(abs(m), 10**digits)
    return f"{sign}{whole}.{frac:0{digits}d}"


def log2_up(x, digits):
    """Certified upper bound of log2 x on the 10^-digits grid: x <= pow2_lo(result) holds exactly."""
    x = F(x)
    scale = 10**digits
    m = math.floor(float_log2(x) * scale) - 2
    while x > pow2_lo(F(m, scale)):
        m += 1
    return grid(m, digits)


def log2_down(x, digits):
    """Certified lower bound of log2 x on the 10^-digits grid: pow2_hi(result) <= x holds exactly."""
    x = F(x)
    scale = 10**digits
    m = math.ceil(float_log2(x) * scale) + 2
    while pow2_hi(F(m, scale)) > x:
        m -= 1
    return grid(m, digits)


def e_minus_128_hi():
    """Upper bound of e^-128: the reciprocal of a lower bound of e, to the power 128."""
    return 1 / exp_lo(F(1)) ** 128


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
    check(all(F(2 ** (g + GRINDING_NONCE_SLACK_BITS), 2**g) == 128 for g in range(1, MAX_GRINDING_BITS + 1)),
          "every target g in 1..57 has 2^(g+7) counters, and 2^(g+7) * 2^-g = 128 exactly, so a search fails with "
          "probability (1 - 2^-g)^(2^(g+7)) <= e^-128 (analytic: 1 - x <= e^-x)")
    small = [g for g in range(1, 6) if F(2**g - 1, 2**g) ** (2 ** (g + GRINDING_NONCE_SLACK_BITS)) <= 1 / exp_hi(F(1)) ** 128]
    check(small == [1, 2, 3, 4, 5], "exact cross-check for g = 1..5: (1 - 2^-g)^(2^(g+7)) is below a rational lower bound of e^-128")
    searches = N_ROOT * (1 + 6 * N_TRY + ONCE)
    eps_pow = searches * e_minus_128_hi()
    print(f"searches = 256 * (1 + 6*4096 + 498) = {searches:,}; eps_pow <= {searches:,} e^-128 "
          f"<= 2^{log2_up(eps_pow, 3)} (certified, rounded up; six digits: 2^{log2_up(eps_pow, 6)})")
    return searches, eps_pow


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
    print("   K5: at C1 the plan has no entry before FoldResponse {level: 0} (fixes-final/code_facts.log part 3), so M_0 = 0.")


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


def digest_count():
    """Live and preview digest steps of Lemma 1.2: fixes-final/code_facts.py's bound at the C1 plan's proof_bound_bytes."""
    spec = importlib.util.spec_from_file_location("code_facts", CODE_FACTS)
    facts = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(facts)
    proof_bytes = int(re.search(r"^proof_bound_bytes\t(\d+)$", PLAN.read_text(), re.M).group(1))
    return facts.digest_bound(proof_bytes), proof_bytes


def plan_pow_entries():
    """(kind, grind_bits, nonce_bits) of every entry of the C1 plan that s12 built and printed."""
    entries = []
    for line in PLAN_RUNS.read_text().splitlines():
        m = re.search(r"\tkind=(\w+)\tmult=\d+\tgrind_bits=(\d+)\tnonce_bits=(\d+)\t", line)
        if m:
            entries.append((m.group(1), int(m.group(2)), int(m.group(3))))
    return entries


def part_f_offsets(searches):
    print("\n## F. Offset derivation of soundness-final.md E0 and E1: capped sampler and digest collisions (Section 1.4)")
    rho = F(99, 2**32)
    rho8 = rho**8
    print(f"rho = 99/2^32; rho^8 <= 2^{log2_up(rho8, 3)}")
    first_accept = sum(rho ** (i - 1) * F(1, 2**32) for i in range(1, 9))
    check(first_accept == (1 - rho8) / Q,
          "capped sampler: Pr[some word among the first 8 is below q and the first such equals x] = (1 - rho^8)/q "
          "for every x in Z_q (exact)")
    check(first_accept + rho8 / Q == F(1, Q),
          "replacing the fallback by a fresh uniform value gives exactly 1/q per value (the ideal sampler of Lemma 1.1)")
    tv = rho8 * F(Q - 99, Q)
    check(tv <= rho8, f"total variation of one capped draw from uniform = rho^8 (q - 99)/q <= rho^8; "
                      f"it is <= 2^{log2_up(tv, 3)}")
    inner = sum(E_SITE.values()) + sum(T_SITE.values())
    check(inner == 619_520, f"E1 table: {inner:,} inner Z_q offsets per verification (soundness-final.md E1: 619,520)")
    check(sum(RESP_SITE.values()) == 245_760, "E1 table: 245,760 response offsets per verification")
    per_phase = sum(v for k, v in E_SITE.items() if k != "L0") + sum(T_SITE.values())
    draws = E_SITE["L0"] + N_ROOT * per_phase
    print(f"Z_q draws of P_256: E_0 once ({E_SITE['L0']:,}; a recomputation of Y_0 repeats the same inputs) + 256 phases x "
          f"{per_phase:,} (E_1..E_5 once per phase, T_1..T_5 for the kept attempt only, K4) = {draws:,}")
    eps_samp = draws * rho8
    print(f"eps_samp <= {draws:,} rho^8 <= 2^{log2_up(eps_samp, 3)} (certified, rounded up)")

    (nd_skip, per_transcript, preview), proof_bytes = digest_count()
    print(f"Lemma 1.2(a), digest skipped on proof-of-work search copies: N_d <= 256 x {per_transcript:,} live steps per "
          f"transcript (proof_bound_bytes {proof_bytes:,}) + {preview:,} preview steps = {nd_skip:,} <= 2^{log2_up(nd_skip, 4)}")
    check(nd_skip == 50_721_536, "N_d(skip) <= 50,721,536 (fixes-final/code_facts.log part 1)")

    entries = plan_pow_entries()
    kinds = [k for k, _, _ in entries]
    check(len(entries) == 519 and kinds.count("ProofOfWork") == ONCE and kinds.count("FoldChallengeWork") == 7,
          f"C1 plan (swarm/s12-codec-plan/plan_C1.log, run): {len(entries)} entries, {kinds.count('ProofOfWork')} once-only "
          f"proof-of-work sites and {kinds.count('FoldChallengeWork')} fold-work sites")
    g_max = max(g for _, g, _ in entries)
    check(g_max == 12 and all(n == g + GRINDING_NONCE_SLACK_BITS for k, g, n in entries if g > 0),
          f"C1 plan: the largest proof-of-work target is g = {g_max} and every search has 2^(g+7) counters, "
          f"so a search tries at most 2^{g_max + GRINDING_NONCE_SLACK_BITS} candidates")
    per_search = 2 ** (g_max + GRINDING_NONCE_SLACK_BITS)
    nd_search = nd_skip + searches * per_search
    print(f"Lemma 1.2(b), digest stepped on every search copy (D4): N_d <= {nd_skip:,} + {searches:,} x 2^19 "
          f"= {nd_search:,} <= 2^{log2_up(nd_search, 4)}")
    once_widths = sum(2**n for k, g, n in entries if k == "ProofOfWork")
    work_widths = [2**n for k, g, n in entries if k == "FoldChallengeWork"]
    by_width = N_ROOT * (once_widths + work_widths[0] + N_TRY * sum(work_widths[1:]))
    check(by_width <= searches * per_search,
          f"informational: with each search at its own counter width from the plan the candidates number {by_width:,} "
          f"<= 2^{log2_up(by_width, 3)}; Lemma 1.2(b) uses the larger {searches:,} x 2^19")
    challenge_group = 2 * 1024 + N_TRY * 2 * (110 + 30 + 12 + 8 + 7 + 5)
    nd_code = searches * per_search + N_ROOT * challenge_group + N_ROOT * 2**32
    check(nd_search <= nd_code,
          f"the code-only honest hash count of soundness-final.md 7.1, H(256) = {searches:,} x 2^19 + 256 x {challenge_group:,} "
          f"+ 256 x 2^32 = {nd_code:,} <= 2^{log2_up(nd_code, 3)}, is at least Lemma 1.2(b)'s count")
    check(nd_code < pow2_lo(F(42022, 1000)), "N_d <= H(256) < 2^42.022 (certified)")
    counts = {"skip": nd_skip, "search": nd_search, "code": nd_code}
    colls = {}
    for name, nd in counts.items():
        colls[name] = F(nd * nd, 2**257)
        check(F(nd * (nd - 1), 2) / 2**256 <= colls[name],
              f"N_d({name}) = {nd:,}: C(N_d, 2)/2^256 <= eps_coll = N_d^2/2^257 <= 2^{log2_up(colls[name], 3)} (certified, rounded up)")
    return eps_samp, colls, counts, preview


def part_g_eps(B, searches, eps_pow, eps_samp, colls, counts, preview):
    print("\n## G. Final epsilon (Section 8): exact rational upper bounds, exponents rounded up")
    b256 = B**256
    eps_z = F(94, Q**4)
    print(f"B^256 <= 2^{log2_up(b256, 3)} (six digits: 2^{log2_up(b256, 6)}); eps_pow <= 2^{log2_up(eps_pow, 3)}; "
          f"eps_samp <= 2^{log2_up(eps_samp, 3)}; eps_Z (v2 charge) = 94/q^4 <= 2^{log2_up(eps_z, 3)}")
    check(b256 > pow2_hi(F(-293694, 1000)), "B^256 > 2^-293.694 for the cited B: the earlier print '<= 2^-293.694' was a rounding to nearest")
    check(colls["skip"] > pow2_hi(F(-205808, 1000)), "N_d(skip)^2/2^257 > 2^-205.808: the earlier print '<= 2^-205.808' was a rounding to nearest")
    unit = F(1, 2**161)
    base = b256 + eps_pow + eps_samp
    headline = pow2_lo(F(-16205, 100))
    limit129 = F(1, 2**129)

    def eps(m0, name):
        return base + m0 * unit + colls[name]

    labels = {"skip": "digest skipped on search copies, N_d = 50,721,536",
              "search": "digest on every search copy, N_d = Lemma 1.2(b)",
              "code": "theorem headline, N_d = H(256) < 2^42.022"}
    for name in ("skip", "search", "code"):
        e0 = eps(0, name)
        check(e0 < headline, f"eps(0) [{labels[name]}] <= 2^{log2_up(e0, 6)} < 2^-162.05 (certified, rounded up)")
    check(eps(0, "skip") > pow2_hi(F(-16205094, 100000)),
          "eps(0) > 2^-162.05094 at N_d = 50,721,536: the earlier '= 2^-162.05094' was a rounding to nearest, not a bound")
    share = eps_pow / eps(0, "code")
    check(share > F(999, 1000), f"eps_pow is more than 99.9% of eps(0) at the headline N_d (floor: {math.floor(share * 10**6) / 10**4:.4f}%)")

    room0 = headline - base
    nd_thr0 = math.isqrt(math.floor(room0 * 2**257))
    check(all(nd <= nd_thr0 for nd in counts.values()),
          f"the 2^-162.05 bound holds for every N_d <= {nd_thr0:,}, which is >= 2^{log2_down(nd_thr0, 3)}; "
          f"the three counts are 2^{log2_up(counts['skip'], 3)}, 2^{log2_up(counts['search'], 3)} and 2^{log2_up(counts['code'], 3)} (upper bounds)")
    print(f"   room in N_d at the headline count: N_d may grow by a factor {math.floor(F(nd_thr0, counts['code']) * 1000) / 1000} "
          f"before eps(0) reaches 2^-162.05")
    live_skip = F(nd_thr0 - preview, N_ROOT)
    check(live_skip > 2**34,
          f"digest skipped on search copies: the bound survives any per-transcript live count below 2^{log2_down(live_skip, 2)} "
          f"(Lemma 1.2 uses 75,246)")
    live_search = F(nd_thr0 - preview - searches * 2**19, N_ROOT)
    check(live_search > 2**32,
          f"digest on every search copy: the bound survives any per-transcript live count below 2^{log2_down(live_search, 2)}")

    m_k2 = 2**32 - 1
    for name in ("skip", "code"):
        e = eps(m_k2, name)
        slack = (limit129 - e) / unit
        check(e < limit129 and F(51, 100) < slack < F(52, 100),
              f"K2-only [{labels[name]}]: eps(2^32 - 1) < 2^-129 with margin at least {math.floor(slack * 10**4) / 10**4:.4f} x 2^-161")
        check(eps(2**32, name) > limit129, f"K2-only [{labels[name]}]: at M_0 = 2^32 the same sum exceeds 2^-129, so 2^-129 is the plan limit's value")
    room129 = limit129 - base - m_k2 * unit
    nd_thr129 = math.isqrt(math.floor(room129 * 2**257))
    check(counts["code"] <= nd_thr129, f"the 2^-129 bound holds for every N_d <= 2^{log2_down(nd_thr129, 3)}")

    e20 = eps(2**20, "code")
    check(e20 < pow2_lo(F(-140999, 1000)), f"with the v2 count M_0 <= 2^20 (superseded by K5): eps <= 2^{log2_up(e20, 6)} < 2^-140.999")
    e395 = base + pow2_hi(F(395, 10) - 161) + colls["code"]
    check(e395 < pow2_lo(F(-1214454, 10000)),
          f"without the vacuous pre-root Z charge, the v2 headline 2^-121.4454 holds for every M_0 <= 2^39.5 "
          f"(eps <= 2^{log2_up(e395, 4)})")
    e_v2 = b256 + eps_pow + eps_z + 2**20 * unit
    check(e_v2 < pow2_lo(F(-1214454, 10000)), f"v2 accounting reproduced: <= 2^{log2_up(e_v2, 6)} < 2^-121.4454")
    return eps(0, "code")


def part_h_adaptive(eps0, nd):
    print("\n## H. Adaptive requests (Section 8.2, Theorem A; not refereed): eps_ad(Q) = (Q + 1) eps(0) + 3 (Q + N_d)^2 / 2^257")
    print(f"   eps(0) and N_d are the theorem headline values: eps(0) <= 2^{log2_up(eps0, 6)}, N_d = {nd:,}; "
          f"eps(0) is rounded up to a multiple of 2^-600 first")

    eps0 = F(math.floor(eps0 * 2**600) + 1, 2**600)

    def eps_ad(q):
        return (q + 1) * eps0 + F(3 * (q + nd) ** 2, 2**257)

    def at_exponent(m):
        return eps_ad(math.floor(pow2_hi(F(m, 100))) + 1)

    for e, claim in ((0, None), (40, F(-12205, 100)), (64, F(-9805, 100)), (80, F(-8205, 100))):
        q = 0 if e == 0 else 2**e
        v = eps_ad(q)
        dig = F(3 * (q + nd) ** 2, 2**257)
        line = (f"Q = {'0' if e == 0 else f'2^{e}'}: (Q + 1) eps(0) <= 2^{log2_up((q + 1) * eps0, 5)}; "
                f"eps_side(Q) <= 2^{log2_up(dig, 3)}; eps_ad(Q) <= 2^{log2_up(v, 5)}")
        if claim is None:
            print("   " + line)
        else:
            check(v < pow2_lo(claim), line + f" < 2^{float(claim):.2f}")
    for target in (64, 40):
        m = math.ceil(50 * (257 - target - math.log2(3))) + 2
        while at_exponent(m) > F(1, 2**target):
            m -= 1
        check(at_exponent(m + 1) > F(1, 2**target),
              f"eps_ad(Q) <= 2^-{target} for every Q <= 2^{grid(m, 2)} (and not at 2^{grid(m + 1, 2)})")
    for e in (40, 64):
        print(f"   Proposition B's extra term Q sqrt(Adv_bind), if Adv_bind is read as 2Q 2^-169.07: "
              f"2^{float(e + F(e + 1, 2) - F(16907, 200)):.2f} at Q = 2^{e}")


def main():
    plan = parse_plan(PLAN)
    published = parse_plan(PUBLISHED_PLAN)
    part_a_windows(plan)
    part_b_norm(plan, published)
    searches, eps_pow = part_c_nonces()
    part_d_hf()
    B = part_e_terms()
    eps_samp, colls, counts, preview = part_f_offsets(searches)
    eps0 = part_g_eps(B, searches, eps_pow, eps_samp, colls, counts, preview)
    part_h_adaptive(eps0, counts["code"])
    print("\nall checks passed" if not FAILS else f"\n{len(FAILS)} FAILED")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
