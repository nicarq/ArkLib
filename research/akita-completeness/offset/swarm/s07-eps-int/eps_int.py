"""eps_int(sch) for the fp32_dense direct 30-variable schedule, term by term.

Paper: ePrint 2026/1983, equations (183), (185)-(195), (211), (214), (215), Definition 10.27.
Inputs: a planner schedule dump (published.tsv or C1_plan.tsv) and the code's challenge ledger
(k5_plan_dump output at Akita revision 999b59f0). All arithmetic is exact (Fraction); log2 is
printed from 80-digit decimals.

usage: python3 -I eps_int.py <schedule.tsv> <plan_dump.txt> <label>
"""
import re
import sys
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from math import comb, factorial

getcontext().prec = 80
LN2 = Decimal(2).ln()


def log2(x):
    x = Fraction(x)
    return (Decimal(x.numerator).ln() - Decimal(x.denominator).ln()) / LN2


def bits(x):
    return f"{-log2(x):.4f}"


Q = 2**32 - 99
E = Q**4
EXT_KAPPA = 2
RANGE_TREE = {8: ([4], []), 16: ([2, 4], [2]), 32: ([4, 4], [4]), 64: ([2, 4, 4], [2, 8])}
NORM_SEGMENT = 4096

schedule_path, ledger_path, label = sys.argv[1], sys.argv[2], sys.argv[3]


def parse_schedule(path):
    levels = []
    for line in open(path):
        cols = line.rstrip("\n").split("\t")
        if not re.fullmatch(r"L\d|T", cols[0]):
            continue
        kv = dict(c.split("=", 1) for c in cols[1:] if "=" in c)
        kv["name"] = cols[0]
        levels.append(kv)
    return levels


def parse_ledger(path):
    sites = defaultdict(list)
    for line in open(path):
        cols = line.rstrip("\n").split("\t")
        if len(cols) < 7 or not cols[0].isdigit():
            continue
        site = cols[1]
        level = int(re.search(r"level: (\d+)", site).group(1))
        name = site.split(" ")[0]
        proto = re.search(r"protocol: (\w+)", site)
        stage = re.search(r"stage: (\d+)", site)
        key = name + (":" + proto.group(1) if proto else "") + (":" + stage.group(1) if stage and name != "SumcheckRound" else "")
        if name == "SumcheckRound":
            key += ":" + stage.group(1)
        field = {c.split("=")[0]: c.split("=")[1] for c in cols[2:]}
        sites[level].append((key, int(field["loss"]), int(field["grind_bits"]), int(field["mult"]), field["kind"]))
    return sites


def shell_and_sampled(d, pm1, pm2, filtered):
    """Full shell size and the size of the family the verifier samples.

    akita-challenges/src/sampler/stream.rs (module doc and SparseChallengeShell::new): an unfiltered
    family is uniform on the first 2^K shell elements with K = floor(log2 rank_space) + weight; an
    operator-norm family has certified exponent 128 (operator_norm_rates).
    """
    rank_space = comb(d, pm1) * comb(d - pm1, pm2)
    shell = rank_space * 2 ** (pm1 + pm2)
    if filtered:
        return shell, None
    return shell, 2 ** (rank_space.bit_length() - 1 + pm1 + pm2)


levels = parse_schedule(schedule_path)
ledger = parse_ledger(ledger_path)
nonterminal = [lv for lv in levels if lv["name"] != "T"]
terminal = [lv for lv in levels if lv["name"] == "T"][0]

rows = []
field_total = 0
fold_terms = []
mu_prev = None
checks = []


def check(name, cond):
    checks.append((name, bool(cond)))


for h, lv in enumerate(nonterminal):
    led = ledger[h]
    by = defaultdict(list)
    for key, loss, grind, mult, kind in led:
        by[key].append((loss, grind, mult))
    d_a = int(lv["d_a"])
    blocks = int(lv["blocks"])
    out_len = int(lv["out"])
    mu = (out_len - 1).bit_length()
    lift = lv["relation"] == "QuotientLift"
    k_ring = 2 * d_a if lift else d_a
    beta = 1 if lv["payload"] == "Compressed" else 0
    b_star = 2 ** int(re.fullmatch(r"base2\^(\d+)x\d+", lv["open"]).group(1))
    degs, fronts = RANGE_TREE[b_star]
    euclid = lv["A_route"].startswith("L2")
    delta_f = int(re.fullmatch(r"base2\^\d+x(\d+)", lv["fold"]).group(1))
    if euclid:
        segments = int(lv["A_width"]) * d_a // NORM_SEGMENT
        n_pair = segments * delta_f * (delta_f + 1) // 2
        n_norm = n_pair + delta_f
    else:
        n_pair, n_norm = 0, 0
    log_n = by["Tau1Point"][0][0]
    pm1, pm2 = (int(x) for x in re.fullmatch(r"pm1:(\d+),pm2:(\d+)", lv["chal"]).groups())
    d_chal = {0: 64}.get(h, 128)
    shell, sampled = shell_and_sampled(d_chal, pm1, pm2, euclid)

    # cross-checks of the schedule-derived parameters against the code's challenge ledger
    check(f"L{h}: mu' = ceil(log2 out) = {mu} equals the code's tau0 width and every Stage-1/Stage-2 round count",
          by["Tau0Point"][0][0] == mu and len(by["SumcheckRound:Stage2:0"]) == mu
          and all(len(by[f"SumcheckRound:Stage1:{s}"]) == mu for s in range(len(degs) - (1 if euclid else 0))))
    code_stage_degs = [by[f"SumcheckRound:Stage1:{s}"][0][0] for s in range(len(degs) - (1 if euclid else 0))]
    if euclid:
        code_stage_degs.append(by["SumcheckRound:PhysicalL2:0"][0][0])
        check(f"L{h}: fused norm stage has mu' rounds", len(by["SumcheckRound:PhysicalL2:0"]) == mu)
    check(f"L{h}: range-tree stage degrees d_s + 1 = {[d + 1 for d in degs]} equal the code's round degrees",
          code_stage_degs == [d + 1 for d in degs])
    code_fronts = [by[f"Stage1InterstageBatch:{s}"][0][0] for s in range(len(fronts))]
    check(f"L{h}: frontier charges m_s - 1 = {[m - 1 for m in fronts]} equal the code's interstage losses",
          code_fronts == [m - 1 for m in fronts])
    check(f"L{h}: beta = {beta} equals presence of the code's CompressionBinary site", (len(by["CompressionBinary"]) == 1) == bool(beta))
    if euclid:
        code_norm = by["L2SubclaimBatch"][0][0] + by["L2NormMerge"][0][0] + by["L2VirtualBatch"][0][0]
        check(f"L{h}: N_norm = N_pair + delta_f = {n_norm} equals code (N_pair - 1) + 1 + delta_f", code_norm == n_norm)
    else:
        check(f"L{h}: no norm sites on the coefficient route", not by["L2NormMerge"])
    check(f"L{h}: W = blocks = {blocks} equals the code's fold-coordinate count", by["FoldChallengeWork"][0][0] == blocks)
    check(f"L{h}: code alpha loss is 2 d - 1 = {2 * d_a - 1} (paper k_ring - 1 = {k_ring - 1})", by["RingSwitchAlpha"][0][0] == 2 * d_a - 1)
    check(f"L{h}: Stage-2 round degree 3", by["SumcheckRound:Stage2:0"][0][0] == 3)
    check(f"L{h}: no Stage 3 (o_h = 0), no claim batch (N_clm = 1, Lambda = 1)",
          not any(k.startswith(("SumcheckRound:Stage3", "SetupBatch", "EvaluationBatch", "ExtensionOpeningClaimBatch")) for k in by))

    terms = [
        ("(189) k_ring", f"d_max={d_a}, {'QuotientLift' if lift else 'QuotientFree'}", k_ring),
        ("(189) ceil(log n_h)", "code relation_row_index_num_vars", log_n),
        ("(189) mu'_h", f"out={out_len}", mu),
        ("(189) beta_h mu'_h", f"beta={beta}", beta * mu),
        ("(189) sum mu'(d_s+1)", f"b*={b_star}, d={degs}", sum(mu * (d + 1) for d in degs)),
        ("(189) sum (m_s-1)", f"m={fronts}", sum(m - 1 for m in fronts)),
        ("(189) 1 + beta_h", "", 1 + beta),
        ("(189) N_norm", f"N_pair={n_pair}, delta_f={delta_f if euclid else '-'}", n_norm),
        ("(189) 3 mu'_h", "", 3 * mu),
        ("(190) o_h 2 log N_setup", "o_h=0", 0),
    ]
    level_num = sum(t[2] for t in terms)
    field_total += level_num
    for eq, par, val in terms:
        rows.append((f"L{h}", eq, par, f"{val}/|E|", Fraction(val, E)))
    rows.append((f"L{h}", "(189)+(190) field subtotal", "", f"{level_num}/|E|", Fraction(level_num, E)))
    fold_terms.append((f"L{h}", blocks, shell, sampled, euclid, f"d={d_chal}, pm1={pm1}, pm2={pm2}"))

    # (191): receiver h >= 2 with nonidentity tensor reduction
    eor = by["SumcheckRound:ExtensionOpeningReduction:0"]
    if eor:
        m_max = len(eor)
        check(f"L{h}: tensor m_max = mu'_(h-1) - kappa = {mu_prev - EXT_KAPPA}; kappa = {EXT_KAPPA}; degree 2",
              m_max == mu_prev - EXT_KAPPA and by["ExtensionOpeningPoint"][0][0] == EXT_KAPPA and eor[0][0] == 2)
        val = EXT_KAPPA + 0 + 2 * m_max
        field_total += val
        rows.append((f"L{h}", "(191) eps_tensor,h", f"kappa={EXT_KAPPA}, N_clm=1, m_max={m_max}", f"{val}/|E|", Fraction(val, E)))
    else:
        check(f"L{h}: coefficient-packing level has no tensor reduction", h < 2)
    mu_prev = mu

hT = len(nonterminal)
byT = defaultdict(list)
for key, loss, grind, mult, kind in ledger[hT]:
    byT[key].append((loss, grind, mult))
m_max = len(byT["SumcheckRound:ExtensionOpeningReduction:0"])
check(f"T: tensor m_max = {mu_prev - EXT_KAPPA}", m_max == mu_prev - EXT_KAPPA and byT["ExtensionOpeningPoint"][0][0] == EXT_KAPPA)
val = EXT_KAPPA + 2 * m_max
field_total += val
rows.append(("T", "(191) eps_tensor,T", f"kappa={EXT_KAPPA}, N_clm=1, m_max={m_max}", f"{val}/|E|", Fraction(val, E)))
b_term = int(terminal["blocks"])
check(f"T: B_term = {b_term} equals the code's terminal fold-coordinate count", byT["FoldChallengeWork"][0][0] == b_term)
pm1, pm2 = (int(x) for x in re.fullmatch(r"pm1:(\d+),pm2:(\d+)", terminal["chal"]).groups())
shellT, _ = shell_and_sampled(128, pm1, pm2, True)
fold_terms.append(("T", b_term, shellT, None, True, f"d=128, pm1={pm1}, pm2={pm2}"))
rows.append(("sch", "(192) eps_grp", "Recv(sch) empty: every N_clm,h = 1", "0", Fraction(0)))
rows.append(("sch", "(193) eps_batch", "Lambda = 1", "0", Fraction(0)))

CERT = 2**128
COMMENT = Fraction(2) ** 128 * Fraction(1477, 1000)  # 2^128.563 rounded down: 2^0.563 = 1.4774...


def fold_sum(mode):
    total = Fraction(0)
    out = []
    for name, w, shell, sampled, filtered, par in fold_terms:
        if filtered:
            size = {"upper": CERT, "comment": COMMENT, "lower": shell, "shell": CERT}[mode]
        else:
            size = shell if mode == "shell" else sampled
        total += Fraction(w, size)
        out.append((name, w, size, par, filtered))
    return total, out


print(f"# eps_int(sch), {label}")
print(f"q = {Q}, |E| = q^4, log2|E| = {log2(E):.10f}")
print()
print("level | equation / term | parameters | value | -log2")
for lvname, eq, par, txt, val in rows:
    print(f"{lvname} | {eq} | {par} | {txt} | {bits(val) if val else '-'}")
fold_upper, detail = fold_sum("upper")
for name, w, size, par, filtered in detail:
    eq = "(183) eps_term = B_term/|C_term|" if name == "T" else "(188) eps_cw,h = W/|C_acc|"
    note = "certified floor 2^128" if filtered else f"sampled family 2^{log2(size):.0f}"
    val = Fraction(w, size)
    print(f"{name} | {eq} | W={w}, {par}, {note} | {w}/2^{log2(size):.3f} = {float(val * 2**128):.4f}/2^128 | {bits(val)}")
print()

field = Fraction(field_total, E)
print(f"field-challenge numerators: sum = {field_total}  ->  {field_total}/|E| = 2^-{bits(field)}")
results = {}
for mode, text in (("upper", "sampled families; filtered families at the certified floor 2^128 (upper bound on eps_int)"),
                   ("comment", "sampled families; filtered families at the 2^128.563 of the code comment"),
                   ("lower", "sampled families; filtered families at the whole shell 2^129.621 (lower bound on eps_int)"),
                   ("shell", "whole shells at L0-L3 as in soundness-final P17 (2^128.088, 2^129.621); filtered at 2^128")):
    fs, _ = fold_sum(mode)
    eps = field + fs
    results[mode] = eps
    print(f"fold+terminal [{mode}] = {float(fs * 2**128):.4f}/2^128; eps_int = {float(eps * 2**128):.4f}/2^128 = 2^-{bits(eps)}   ({text})")
print()

eps_hi, eps_lo = results["upper"], results["lower"]
print("share of eps_int (upper):")
shares = defaultdict(Fraction)
for lvname, eq, par, txt, val in rows:
    if "subtotal" in eq:
        continue
    shares[re.sub(r"^\(\d+\) ", "", eq).split(",")[0] if not eq.startswith("(189) k_ring") else "k_ring"] += val
for name, w, size, par, filtered in detail:
    shares["fold " + name] += Fraction(w, size)
for key, val in sorted(shares.items(), key=lambda kv: -kv[1]):
    if val:
        print(f"  {key:28s} {float(val * 2**128):10.3f}/2^128  {float(100 * val / eps_hi):6.2f}%")
kring01 = Fraction(2 * 4096, E)
print(f"  k_ring at L0 and L1 alone: 8192/|E| = {float(100 * kring01 / eps_hi):.2f}% of eps_int; without them eps_int would be 2^-{bits(eps_hi - kring01)}")
print()

print("## (195)/(214): lambda_eff = -log2((Q_max + 1) eps_int);  (215) ceiling with c = 4096;  (211): -log2(eps_int + Q eps_max)")
eps_max_nocredit = Fraction(4095, E)
# with the work predicate of Lemma 10.42 (eps_st,t = 2^-g_t N_t/|E|): the largest weight over all stages and fold coordinates
weights = []
for level, entries in ledger.items():
    for key, loss, grind, mult, kind in entries:
        if kind == "kind=ProofOfWork" or kind == "ProofOfWork":
            n_t = loss
            if key == "RingSwitchAlpha":
                n_t = (2 * 2048 if level < 2 else 128) - 1
            weights.append((Fraction(n_t, E) / 2**grind, f"level {level} {key} N={n_t} g={grind}"))
for name, w, size, par, filtered in detail:
    weights.append((Fraction(1, size), f"{name} fold coordinate 1/|C|"))
eps_max_credit, where = max(weights)
print(f"eps_max without work-predicate credit = (k_ring - 1)/|E| = 4095/|E| = 2^-{bits(eps_max_nocredit)}")
print(f"eps_max with the 2^-g_t factor of Lemma 10.42 = 2^-{bits(eps_max_credit)} at [{where}]")
print("Q_max | (214) lambda_eff [eps upper, eps lower] | (215) ceiling | (211) no credit [upper, lower] | (211) with 2^-g_t credit")
for lq in (42, 64, 80, 128):
    qm = 2**lq
    lam = [-log2((qm + 1) * e) for e in (eps_hi, eps_lo)]
    ceil215 = log2(E) - 12 - log2(qm + 1)
    a211 = [-log2(e + qm * eps_max_nocredit) for e in (eps_hi, eps_lo)]
    c211 = -log2(eps_hi + qm * eps_max_credit)
    print(f"2^{lq} | [{lam[0]:.4f}, {lam[1]:.4f}] | {ceil215:.4f} | [{a211[0]:.4f}, {a211[1]:.4f}] | {c211:.4f}")
print(f"per query: -log2 eps_int in [{bits(eps_hi)}, {bits(eps_lo)}]; -log2 eps_max = {bits(eps_max_nocredit)} (no credit), {bits(eps_max_credit)} (credit)")
print(f"cited bracket [2^-114.548, 2^-114.307]: contains the computed interval: {Decimal('114.307') <= -log2(eps_hi) and -log2(eps_lo) <= Decimal('114.548')}")
print(f"margin to the cited ends: upper end {-log2(eps_hi) - Decimal('114.307'):.4f} bits, lower end {Decimal('114.548') - (-log2(eps_lo)):.4f} bits")
print(f"shell-size reading (soundness-final P17 inputs, exact shapes): 2^-{bits(results['shell'])}; "
      f"sampled-family reading is larger by {log2(eps_hi) - log2(results['shell']):.4f} bits")
print()
print("## cross-checks against the code's challenge ledger")
for name, ok in checks:
    print(("ok   " if ok else "FAIL ") + name)
print(f"{sum(ok for _, ok in checks)}/{len(checks)} checks pass")
print(f"EPS_NUM_OVER_2^128_UPPER {float(eps_hi * 2**128):.6f}")
sys.exit(0 if all(ok for _, ok in checks) else 1)
