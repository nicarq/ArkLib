"""s12-codec-plan: exact checks of K1 to K4, the codec and sampler pools, eps_pow and E_plan.

Inputs are the logs written by the examples s12_plan and s12_events (built in
/tmp/akita-swarm/s12-codec-plan at Akita 999b59f0 plus pricing/planner-probe.patch).
Run: python3 -I s12_analysis.py > s12_analysis.log
"""
import math
import re
import sys
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
getcontext().prec = 80
FAILS = []


def check(label, ok):
    print(("PASS  " if ok else "FAIL  ") + label)
    if not ok:
        FAILS.append(label)


def log2_frac(x):
    x = Fraction(x)
    if x == 0:
        return float("-inf")
    n, d = x.numerator, x.denominator
    shift = n.bit_length() - d.bit_length()
    scaled = Fraction(n, d) / Fraction(2) ** shift
    return shift + math.log2(float(scaled))


def binom_range(n, p, lo, hi):
    """Exact Pr[lo <= Bin(n, p) < hi] for a Fraction p, in integer arithmetic."""
    a, d = p.numerator, p.denominator
    b = d - a
    total = 0
    for j in range(max(lo, 0), min(hi, n + 1)):
        total += math.comb(n, j) * a**j * b ** (n - j)
    return Fraction(total, d**n)


def binom_tail_ge(n, p, lo):
    return binom_range(n, p, lo, n + 1)


def binom_tail_lt(n, p, hi):
    return binom_range(n, p, 0, hi)


def binom_tail_ge_upper_log2(n, p, lo):
    """log2 of an upper bound on Pr[Bin(n, p) >= lo]: C(n, lo) p^lo / (1 - ratio), with (1 - p)^(n - lo) <= 1
    dropped and the terms above lo bounded by a geometric series. C(n, lo) is exact; the logs are floats."""
    ratio = float(Fraction(n - lo, lo + 1) * p / (1 - p))
    assert ratio < 1
    comb = math.comb(n, lo)
    shift = max(comb.bit_length() - 1000, 0)
    log_comb = shift + math.log2(comb >> shift)
    return log_comb + lo * math.log2(float(p)) - math.log2(1 - ratio)


# ---------------------------------------------------------------- part A
print("## A. jolt-transcript pool rule (challenge.rs:162-185), ported and compared with the code")
Q = 2**32 - 99
RHO = Fraction(99, 2**32)
R_BITS = 32 - (99 - 1).bit_length()


def ceil_log2(n):
    return (n - 1).bit_length()


def pool_candidates(coords):
    """Returns (k, candidates before rounding, candidates after rounding to a word) or None."""
    if coords == 0:
        return (0, 0, 0)
    k = 0
    while True:
        cand = coords + k
        margin = R_BITS - ceil_log2(cand)
        if margin <= 0:
            return None
        if (k + 1) * margin >= 161:
            return (k, cand, cand + (cand % 2))
        k += 1


def challenge_bytes(length):
    got = pool_candidates(4 * length)
    return None if got is None else 4 * got[2]


table = {}
for line in (HERE / "codec_table.log").read_text().splitlines():
    _, length, value = line.split("\t")
    table[int(length)] = None if value == "None" else int(value[5:-1])
mismatch = [n for n, v in table.items() if challenge_bytes(n) != v]
print(f"R = {R_BITS}; lengths compared with <FpExt4<Prime32Offset99> as ChallengeCodec>::challenge_bytes: {len(table)}")
check("Python port of pool_bytes equals the compiled codec on every tabulated length (1..4200, then up to 2^23)", not mismatch)
cap_len = max(n for n, v in table.items() if v is not None and v <= 2**24)
over = min(n for n, v in table.items() if v is None or v > 2**24)
print(f"largest tabulated length within the 2^24-byte cap: {cap_len} ({table[cap_len]} bytes); first tabulated length refused: {over}")
bytes_to_len = {}
for n in range(1, 4201):
    bytes_to_len.setdefault(table[n], []).append(n)
check("length -> bytes is injective on 1..4200, so a byte count identifies the length", all(len(v) == 1 for v in bytes_to_len.values()))


def codec_failure(length):
    """Exact Pr[fewer than 4*length of the squeezed candidates are below q]."""
    k, cand, rounded = pool_candidates(4 * length)
    need = 4 * length
    return k, rounded, binom_tail_ge(rounded, RHO, rounded - need + 1)


# ---------------------------------------------------------------- part B
print()
print("## B. the plan and the live transcript (K1 lengths, K2, K4)")
plan_runs = []
fold_family = {}
plan_text = (HERE / "plan_C1.log").read_text()
for line in plan_text.splitlines():
    m = re.match(r"(\d+)\t(\w+)(?: \{ (.*) \})?\tkind=(\w+)\tmult=(\d+)\tgrind_bits=(\d+)\tnonce_bits=(\d+)\tloss=(\d+)", line)
    if m:
        fields = dict(kv.split(": ") for kv in m.group(3).split(", ")) if m.group(3) else {}
        plan_runs.append(dict(site=m.group(2), fields=fields, kind=m.group(4), mult=int(m.group(5)), g=int(m.group(6)), nb=int(m.group(7))))
    if line.startswith("fold_family"):
        parts = line.split("\t")
        kv = dict(p.split("=", 1) for p in parts[2:] if "=" in p)
        fold_family[parts[1]] = kv
pub_runs = [l for l in (HERE / "plan_published.log").read_text().splitlines() if re.match(r"\d+\t", l)]
c1_runs = [l for l in plan_text.splitlines() if re.match(r"\d+\t", l)]
check("C1 plan (planner at cap factors 1, 1.1, 1) has the same 519 runs as the published row", pub_runs == c1_runs and len(c1_runs) == 519)
check("C1 schedule differs from the published one (so the comparison is not vacuous)", "schedule_equals_published=false" in plan_text)
expanded = sum(r["mult"] for r in plan_runs)
print(f"runs = {len(plan_runs)}, expanded entries = {expanded}")
check("expanded entry count is 1,715", expanded == 1715)
kinds = {}
for r in plan_runs:
    kinds[r["kind"]] = kinds.get(r["kind"], 0) + 1
print("runs by kind:", kinds)
check("every proof-of-work entry has nonce width g + 7 and 1 <= g <= 57", all(r["nb"] == r["g"] + 7 and 1 <= r["g"] <= 57 for r in plan_runs if r["kind"] in ("ProofOfWork", "FoldChallengeWork")))
check("every FoldResponse entry has nonce width 12 and no proof of work", all(r["nb"] == 12 and r["g"] == 0 and r["mult"] == 1 for r in plan_runs if r["kind"] == "FoldResponse"))
check("only FoldChallengeGroup runs have multiplicity above 1", all(r["mult"] == 1 for r in plan_runs if r["kind"] != "FoldChallengeGroup"))
print("FoldChallengeGroup multiplicities:", [r["mult"] for r in plan_runs if r["kind"] == "FoldChallengeGroup"])
print("FoldChallengeWork targets by level:", [(r["fields"]["level"], r["g"]) for r in plan_runs if r["kind"] == "FoldChallengeWork"])
pow_g = {}
for r in plan_runs:
    if r["kind"] == "ProofOfWork":
        pow_g[r["g"]] = pow_g.get(r["g"], 0) + 1
print("once-only proof-of-work targets (g: count):", dict(sorted(pow_g.items())), "total", sum(pow_g.values()))


def load_events(path, role):
    out = []
    for line in Path(path).read_text().splitlines():
        m = re.match(rf"\[{role}\] (\d+)\t(\w+)\t(.*)", line)
        if m:
            kv = dict(p.split("=") for p in m.group(3).split("\t"))
            out.append(dict(kind=m.group(2), **{k: int(v) for k, v in kv.items()}))
    return out


LEVEL_NAMES = ["L0", "L1", "L2", "L3", "L4", "L5", "T"]
field_lengths_seen = {}
for tag in ("first0", "first5", "first200"):
    path = HERE / f"events_nv30_{tag}.log"
    text = path.read_text()
    kept = re.findall(r"s12_kept_nonce\t(\d+)", text)
    ok_run = "verified=true" in text and "prover_and_verifier_event_streams_equal=true" in text
    print(f"-- run {tag}: kept fold nonces {kept}, verifier accepted: {ok_run}")
    check(f"{tag}: the unmodified verifier accepts", ok_run)
    events = load_events(path, "verifier")
    check(f"{tag}: 2,066 verifier events parsed", len(events) == 2066)
    cursor = 0
    grinding = [e for e in events if e["kind"] in ("FoldResponseNonce", "GrindingNonce", "GrindingCheck", "Challenge")]
    index = 0
    order_ok = True
    lengths = {}
    for r in plan_runs:
        def take(kind):
            global index
            e = grinding[index] if index < len(grinding) else None
            index += 1
            return e if e is not None and e["kind"] == kind else None
        level = int(r["fields"].get("level", -1))
        if r["kind"] == "FoldResponse":
            e = take("FoldResponseNonce")
            order_ok &= e is not None and e["family"] == 104 and e["level"] == level and e["detail"] == 12
        elif r["kind"] in ("FoldChallengeWork", "ProofOfWork"):
            n, c = take("GrindingNonce"), take("GrindingCheck")
            detail = r["g"] | (r["nb"] << 8)
            order_ok &= n is not None and c is not None and n["detail"] == detail and c["detail"] == detail and c["challenge_bytes"] == 8 and n["level"] == level
            if r["kind"] == "ProofOfWork":
                ch = take("Challenge")
                order_ok &= ch is not None and ch["family"] == n["family"] and ch["level"] == level and ch["family"] != 7
                if ch is not None:
                    length = bytes_to_len.get(ch["challenge_bytes"], [None])[0]
                    order_ok &= length is not None
                    lengths.setdefault(length, []).append(r["site"])
        elif r["kind"] == "FoldChallengeGroup":
            ch = take("Challenge")
            want = int(fold_family[LEVEL_NAMES[level]]["message_len"])
            order_ok &= ch is not None and ch["family"] == 7 and ch["level"] == level and ch["challenge_bytes"] == want
    check(f"{tag}: nonce, proof-of-work and challenge records follow the plan run by run, each field challenge directly after its own proof of work (K2)", order_ok and index == len(grinding))
    k4 = True
    for i, e in enumerate(events):
        if e["kind"] == "FoldResponseNonce":
            seq = [x["kind"] for x in events[i : i + 5]]
            k4 &= seq[:4] == ["FoldResponseNonce", "GrindingNonce", "GrindingCheck", "Challenge"] and events[i + 3]["family"] == 7
            k4 &= i + 4 >= len(events) or seq[4] in ("ProofAtoms", "ProofLength", "PublicValue")
    check(f"{tag}: every fold is nonce, proof of work, one fold challenge message, then an absorbed message (K4 order)", k4)
    field_lengths_seen = lengths
    print(f"   field challenge messages: {sum(len(v) for v in lengths.values())}; lengths (len: count): " + str({k: len(v) for k, v in sorted(lengths.items())}))
check("498 field challenge messages, one per ProofOfWork plan entry", sum(len(v) for v in field_lengths_seen.values()) == 498 == sum(pow_g.values()))
check("every field challenge message has at most 64 elements (K1)", max(field_lengths_seen) <= 64)
print("sites by length:", {k: sorted(set(v)) for k, v in sorted(field_lengths_seen.items())})

# ---------------------------------------------------------------- part C
print()
print("## C. exact failure probability of one field challenge message, per length")
print("len\tcoordinates\tk\tcandidates squeezed\tbytes\tlog2 Pr[fail] exact\tmessages in the plan")
worst_seen = Fraction(0)
total_seen = Fraction(0)
for length in sorted(field_lengths_seen):
    k, rounded, p = codec_failure(length)
    count = len(field_lengths_seen[length])
    worst_seen = max(worst_seen, p)
    total_seen += count * p
    print(f"{length}\t{4 * length}\t{k}\t{rounded}\t{4 * rounded}\t{log2_frac(p):.3f}\t{count}")
print(f"worst occurring message: 2^{log2_frac(worst_seen):.3f}; sum over the 498 messages of one transcript: 2^{log2_frac(total_seen):.3f}")
check("every occurring length fails with probability below 2^-161", worst_seen < Fraction(1, 2**161))
print("the rule is the same for every length; there is no separate rule above 64 elements.")
worst_all = (None, Fraction(0))
for length in range(1, 65):
    _, _, p = codec_failure(length)
    if p > worst_all[1]:
        worst_all = (length, p)
print(f"exact, max over len 1..64: len {worst_all[0]}, 2^{log2_frac(worst_all[1]):.3f}")
check("exact failure below 2^-161 for every length 1..64", worst_all[1] < Fraction(1, 2**161))
worst_up = (None, -1e9)
for length in list(range(65, 4201)) + [65536, 1048560]:
    k, cand, rounded = pool_candidates(4 * length)
    upper = binom_tail_ge_upper_log2(rounded, RHO, rounded - 4 * length + 1)
    if upper > worst_up[1]:
        worst_up = (length, upper)
    if length in (65, 256, 1024, 1025, 4096, 65536, 1048560):
        margin = R_BITS - ceil_log2(cand)
        print(f"len {length}: k = {k}, candidates {rounded}, margin R - L = {margin}, Pr[fail] <= 2^{upper:.2f} (upper bound)")
print(f"upper bound, max over len 65..4200, 65536, 1048560: len {worst_up[0]}, 2^{worst_up[1]:.2f}")
check("failure below 2^-161 for every length 65..4200 and at 65536 and 1048560 (largest tabulated length under the byte cap)", worst_up[1] < -161.5)

# ---------------------------------------------------------------- part D
print()
print("## D. the sparse fold-challenge sampler (akita-challenges sampler/stream.rs)")


def pool_len(w, u, v, r_num, r_den):
    scale, fail_bits = 224, 161

    def chernoff(b):
        bu, wv = b * u, w * v
        return bu > wv and (bu - wv) ** 2 >= scale * b * u * v

    half = scale // 2
    least = max(((w + half + math.isqrt((2 * w + half) * half)) * v) // u, w)
    while least > w and chernoff(least - 1):
        least -= 1
    while not chernoff(least):
        least += 1
    pool = least
    for bits in range(w.bit_length(), (least - 1).bit_length() + 1):
        low = max(w, 1 << (bits - 1))
        high = min((1 << bits) - 1, least - 1)
        tail = -(-((w - 1) * bits + fail_bits) * r_den // r_num)
        first = max(w - 1 + tail, low)
        if first <= high:
            pool = first
            break
    return pool


SHELL = math.comb(128, 31)
RANK_BITS = (SHELL - 1).bit_length()
IN_RANGE = Fraction(SHELL, 2**RANK_BITS)
print(f"C(128, 31) = 2^{math.log2(SHELL):.4f}; rank bits = {RANK_BITS}; in-range rate = {float(IN_RANGE):.6f}")
ALPHA_CERT = Fraction(480273907, 10**9)
rows = []
for name in LEVEL_NAMES:
    fam = fold_family[name]
    w, cand, bits = int(fam["count"]), int(fam["candidates"]), int(fam["candidate_bits"])
    filtered = fam["rejection"] != "None"
    if not filtered:
        check(f"{name}: unfiltered family, candidates = count = {w}, no pool and no run-out", cand == w)
        continue
    check(f"{name}: pool {cand} for W = {w} equals the ported pool_len at accept 5999/10000, fail bits 132/100", cand == pool_len(w, 5999, 10000, 132, 100))
    check(f"{name}: candidate width {bits} = rank bits {RANK_BITS} + 31 sign bits", bits == RANK_BITS + 31)
    out = [name, w, cand]
    for label, alpha in (("12/25", Fraction(12, 25)), ("0.480273907", ALPHA_CERT), ("sizing 0.5999 combined", None)):
        p = Fraction(5999, 10000) if alpha is None else IN_RANGE * alpha
        out.append(log2_frac(binom_tail_lt(cand, p, w)))
    rows.append(out)
print("level\tW\tpool\tlog2 run-out at alpha=12/25\tat alpha=0.480273907\tat the code's sizing rate 0.5999")
for r in rows:
    print(f"{r[0]}\t{r[1]}\t{r[2]}\t{r[3]:.3f}\t{r[4]:.3f}\t{r[5]:.3f}")
check("run-out at the certified rate is below 2^-79 at L4, L5 and T (the figure in g_k)", all(r[3] < -79 for r in rows))
check("run-out at the certified rate is NOT below 2^-161 (the 2^-161 figure belongs to the unproved sizing rate)", all(r[3] > -161 for r in rows))
attempts = 256 * 4096
upper = sum(2.0 ** r[3] for r in rows) * attempts
print(f"if a run-out aborted the prover instead of rejecting the attempt, the charge over 256 * 4,096 attempts per level would be 2^{math.log2(upper):.2f}")

# ---------------------------------------------------------------- part E
print()
print("## E. eps_pow from the plan")


def search_fail_log2(g):
    """log2 of (1 - 2^-g)^(2^(g+7)), 80-digit decimal."""
    x = Decimal(1) - Decimal(2) ** (-g)
    return (Decimal(2) ** (g + 7)) * x.ln() / Decimal(2).ln()


E128 = Decimal(-128) / Decimal(2).ln()
print(f"log2 e^-128 = {E128:.6f}")
for g in sorted(set(r["g"] for r in plan_runs if r["g"] > 0)):
    print(f"g = {g}: counters 2^{g + 7}, log2 Pr[search exhausts] = {search_fail_log2(g):.6f}")
check("every per-search failure is below e^-128", all(search_fail_log2(g) < E128 for g in range(1, 58)))
work = {int(r["fields"]["level"]): r["g"] for r in plan_runs if r["kind"] == "FoldChallengeWork"}
searches = 256 * (1 + 6 * 4096 + sum(pow_g.values()))
check("search count 256 * (1 + 6 * 4,096 + 498) = 6,419,200", searches == 6419200)


def pw(g):
    return Decimal(2) ** search_fail_log2(g)


per_phase = pw(work[0]) + sum(4096 * pw(work[l]) for l in range(1, 7)) + sum(c * pw(g) for g, c in pow_g.items())
exact_union = 256 * per_phase
proof_bound = Decimal(searches) * (Decimal(-128)).exp()
print(f"proof's bound 6,419,200 * e^-128 = 2^{proof_bound.ln() / Decimal(2).ln():.5f}")
print(f"union bound with each search at its own target = 2^{exact_union.ln() / Decimal(2).ln():.5f}")
check("the proof's eps_pow = 2^-162.051 reproduces and is an upper bound on the per-target sum", abs(float(proof_bound.ln() / Decimal(2).ln()) + 162.051) < 5e-4 and exact_union < proof_bound)
shares = {f"fold work L{l} (g={work[l]})": 256 * (4096 if l else 1) * pw(work[l]) for l in range(0, 7)}
shares["498 once-only sites"] = 256 * sum(c * pw(g) for g, c in pow_g.items())
for k, v in shares.items():
    print(f"   {k}: 2^{v.ln() / Decimal(2).ln():.3f}")

# ---------------------------------------------------------------- part F
print()
print("## F. E_plan and the honest hash count H(256)")
max_g = max(r["g"] for r in plan_runs)
check("largest proof-of-work target in the plan is 12, so a search is at most 2^19 hashes", max_g == 12)
for label, eplan in (("E_plan = 1,715 (the plan)", expanded), ("E_plan = 2^16", 2**16), ("E_plan = 2^32", 2**32)):
    h = 256 * (1 + 6 * 4096 + 498) * 2**19 + 256 * 1411072 + 256 * eplan
    print(f"{label}: H(256) = 2^{math.log2(h):.4f}")
check("E_plan = 1,715 <= 2^16", expanded <= 2**16)
h_true = 256 * (1 + 6 * 4096 + 498) * 2**19 + 256 * 1411072 + 256 * expanded
check("with the plan's E_plan the formula gives H(256) < 2^42", h_true < 2**42)

print()
print("FAILED: " + "; ".join(FAILS) if FAILS else "ALL CHECKS PASS")
sys.exit(1 if FAILS else 0)
