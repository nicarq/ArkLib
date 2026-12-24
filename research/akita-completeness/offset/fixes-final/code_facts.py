#!/usr/bin/env python3
"""Code facts behind the final fixes (fixes-final/CHANGES.md), read from the pristine sources.

Usage: python3 -I code_facts.py > code_facts.log

Sources, read only:
  AKITA       ~/.cargo/git/checkouts/akita-deccb47facf8d8da/999b59f, git HEAD 999b59f0 (no local patch)
  JOLT        ~/.cargo/git/checkouts/jolt-bc4943ecdf5f6930/25d87ba/crates/jolt-transcript, git HEAD 25d87ba
  SPONGEFISH  ~/.cargo/registry/src/index.crates.io-1949cf8c6b5b557f/spongefish-0.8.0
A citation check opens the cited file, takes the cited line range and requires the quoted text in it.

Part 1  G1: the honest digest count N_d of P_256, from the absorb sites of the code.
Part 2  G2: the L0 and L1 inputs of rho_0 and rho_1, and rho_0 and rho_1 recomputed from them.
Part 3  K5: at C1 no plan entry precedes fold 0's attempt nonce, so no field challenge is drawn before the root loop.
Part 4  W2: in the Stage 2 oracle, gamma multiplies only eq~(r_v, x) w (w + 1).
Part 5  W3: the preview, grind and commit lines cited by K4 and E0.
Part 6  G5: the archived planner patch and the planner reruns at factor 1.0.

digest_bound() is imported by completeness-final/final.py.
"""
import math
import re
import subprocess
import sys
from decimal import Decimal, getcontext
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
OFF = HERE.parent
HOME = Path.home()
ROOTS = {
    "akita": HOME / ".cargo/git/checkouts/akita-deccb47facf8d8da/999b59f",
    "jolt": HOME / ".cargo/git/checkouts/jolt-bc4943ecdf5f6930/25d87ba/crates/jolt-transcript",
    "spongefish": HOME / ".cargo/registry/src/index.crates.io-1949cf8c6b5b557f/spongefish-0.8.0",
    "off": OFF,
}
AKITA_REV = "999b59f0b4ba5caa8790d48cb2fd8d14a5e99719"
JOLT_REV_PREFIX = "25d87ba"
C1_PLAN = OFF / "completeness-v2" / "planner" / "L4x1_L5x1.1_Tx1.tsv"

N_ROOT = 256
N_TRY = 4096
STAGES_AFTER_L0 = 6
FOLD_LEVELS = 6
KEPT_ATTEMPTS = 7
CONSTRUCTION_STEPS = 3
PREVIEW_STEPS = 5
PUBLIC_ABSORBS = {
    "bind_instance (one statement record)": 1,
    "root commitment digest, one group": 1,
    "root opening point, one group": 1,
    "group point, at most one per fold level": FOLD_LEVELS,
    "scalar openings, at most one per fold level": FOLD_LEVELS,
    "EOR prefix, at most one per fold level and one at T": FOLD_LEVELS + 1,
    "terminal point and terminal opening, one group": 2,
    "sum-check claims: 7 call sites per fold level, product loop counted twice, both leaf branches, plus T's EOR":
        FOLD_LEVELS * 7 + 1,
    "Stage 3 setup bytes, offloaded folds only, at most one per fold level": FOLD_LEVELS,
}

FAILS = []


def check(ok, msg):
    print(("PASS " if ok else "FAIL ") + msg)
    if not ok:
        FAILS.append(msg)


def lines_of(root, rel):
    return (ROOTS[root] / rel).read_text().splitlines()


def cite(root, rel, lo, hi, needle):
    text = "\n".join(lines_of(root, rel)[lo - 1:hi])
    check(needle in text, f"cite {root}:{rel}:{lo}-{hi} contains {needle!r}")


def git_head(path):
    out = subprocess.run(["git", "-C", str(path), "rev-parse", "HEAD"], capture_output=True, text=True)
    return out.stdout.strip()


def attempts():
    return N_ROOT * (1 + STAGES_AFTER_L0 * N_TRY)


def digest_bound(proof_bytes):
    """Upper bound on the H_dig evaluations of one run of P_256, as (total, per-transcript live steps, preview steps).

    Per transcript (one per root phase, Y_0 counted again in every phase): the 3 construction steps, one step per
    prover-message absorb (each writes at least one byte of the proof, so at most proof_bytes of them), one empty
    absorb per kept attempt, and the public absorbs. Per fold attempt: a preview's construction steps, its nonce
    word and its accepted proof-of-work counter.
    """
    per_transcript = CONSTRUCTION_STEPS + proof_bytes + KEPT_ATTEMPTS + sum(PUBLIC_ABSORBS.values())
    preview = PREVIEW_STEPS * attempts()
    return N_ROOT * per_transcript + preview, per_transcript, preview


def plan_rows(path):
    rows, scalars = {}, {}
    for line in path.read_text().splitlines():
        parts = line.split("\t")
        if parts[0] in ("L0", "L1", "L2", "L3", "L4", "L5", "T"):
            rows[parts[0]] = dict(p.split("=", 1) for p in parts[1:] if "=" in p)
        elif len(parts) == 2:
            scalars[parts[0]] = parts[1]
    return rows, scalars


def part1():
    print("## 1. G1: honest digest count N_d of P_256")
    check(git_head(ROOTS["akita"]) == AKITA_REV, f"pristine Akita checkout is at {AKITA_REV}")
    check(git_head(ROOTS["jolt"]).startswith(JOLT_REV_PREFIX), f"jolt-transcript checkout is at {JOLT_REV_PREFIX}")
    print("Construction of a channel: E0 sets d := H_dig(T_DIG), and spongefish absorbs the session id and the instance.")
    cite("spongefish", "src/narg_prover.rs", 141, 153, "H::init(session_id.as_bytes())")
    cite("spongefish", "src/narg_prover.rs", 141, 153, "duplex_sponge_state.absorb(encoded.as_ref());")
    cite("spongefish", "src/duplex_sponge.rs", 333, 338, "sponge.absorb(P::U::encode_bytes(session_id).as_ref());")
    print("Every prover-message absorb writes at least one byte to the proof, except the empty absorb of FoldWork::commit.")
    cite("akita", "crates/akita-transcript/src/proof_stream.rs", 470, 475, "if wire.is_empty()")
    cite("akita", "crates/akita-transcript/src/proof_stream.rs", 609, 613, "out.extend_from_slice(&len.to_le_bytes())")
    cite("akita", "crates/akita-transcript/src/proof_stream/nonce.rs", 54, 63, "encoded.len += 1;")
    cite("akita", "crates/akita-transcript/src/proof_stream/nonce.rs", 72, 78, "out.extend_from_slice(nonce.wire().as_ref())")
    cite("jolt", "src/prover.rs", 147, 164, "narg.extend_from_slice(Leb128::new(nonce).as_bytes())")
    cite("jolt", "src/pow.rs", 125, 137, "len += 1;")
    cite("akita", "crates/akita-transcript/src/proof_stream.rs", 945, 949, "|_| [0u8; 0],")
    print("Public absorbs are skipped when empty.")
    cite("akita", "crates/akita-transcript/src/proof_stream/channel.rs", 80, 84, "if !bytes.is_empty()")
    print("A fold attempt's preview: a detached channel, the nonce word, then the proof-of-work counter.")
    cite("akita", "crates/akita-transcript/src/proof_stream.rs", 965, 966, "ProverChannel::new_with_seed(&PREVIEW_SESSION")
    cite("akita", "crates/akita-transcript/src/proof_stream.rs", 969, 969, "state.public_message_as(&NonceAtom::new(nonce)")
    cite("akita", "crates/akita-transcript/src/proof_stream.rs", 992, 992, "jolt_transcript::ProverTranscript::grind(&mut self.state, bits)")
    cite("akita", "crates/akita-types/src/transcript_grinding/replay.rs", 314, 316, "state.grind(bits)")

    print("Enumeration: every absorb call site in the non-test sources of the Akita crates.")
    pattern = re.compile(r"\bpublic_bytes\(|\bpublic_fields(::<[^>]*>)?\(|\bpublic_extensions(::<[^>]*>)?\(|"
                         r"\.public\(|\bpublic_message(_as)?\(|\bprover_message(_with|_as)?\(|"
                         r"\bbind_instance\(|::grind\(|\.grind\(")
    found = set()
    crates = ROOTS["akita"] / "crates"
    for path in sorted(crates.glob("*/src/**/*.rs")):
        rel = str(path.relative_to(crates))
        if "/tests/" in rel or rel.endswith("tests.rs") or "/benches/" in rel:
            continue
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if re.match(r"\s*(pub(\([a-z]+\))?\s+)?mod tests\b", line):
                break
            stripped = line.strip()
            if stripped.startswith("//") or re.search(r"\bfn (public|prover_message|bind_instance|grind)", line):
                continue
            if pattern.search(line):
                found.add(f"{rel}:{number}")
    classified = {
        "akita-transcript/src/proof_stream.rs:270": "public: bind_instance's record",
        "akita-transcript/src/proof_stream.rs:474": "prover message: send_padded, nonempty only",
        "akita-transcript/src/proof_stream.rs:497": "verifier receive",
        "akita-transcript/src/proof_stream.rs:571": "verifier receive",
        "akita-transcript/src/proof_stream.rs:609": "prover message: u32 length word, 4 bytes",
        "akita-transcript/src/proof_stream.rs:627": "verifier receive",
        "akita-transcript/src/proof_stream.rs:652": "public: public_bytes helper",
        "akita-transcript/src/proof_stream.rs:674": "public: public_fields helper",
        "akita-transcript/src/proof_stream.rs:699": "public: public_extensions helper",
        "akita-transcript/src/proof_stream.rs:945": "FoldWork::commit empty absorb, one per kept attempt",
        "akita-transcript/src/proof_stream.rs:969": "preview nonce word",
        "akita-transcript/src/proof_stream.rs:992": "preview proof of work (jolt grind)",
        "akita-transcript/src/proof_stream/channel.rs:82": "ProofChannel::public, prover side, nonempty only",
        "akita-transcript/src/proof_stream/channel.rs:123": "ProofChannel::public, verifier side",
        "akita-transcript/src/proof_stream/nonce.rs:73": "prover message: send_nonce, at least 1 byte",
        "akita-transcript/src/proof_stream/nonce.rs:89": "verifier receive",
        "akita-types/src/transcript_grinding/replay.rs:315": "live proof of work (jolt grind), at least 1 byte",
        "akita-types/src/transcript_grinding/replay.rs:449": "preview proof of work (FoldPreview::grind)",
        "akita-prover/src/protocol/prove/execution.rs:368": "public: bind_instance, once",
        "akita-prover/src/opening.rs:243": "public: root commitment digest per group",
        "akita-prover/src/opening.rs:254": "public: root point per group",
        "akita-prover/src/protocol/prove/fold/mod.rs:247": "public: group point per level",
        "akita-prover/src/protocol/prove/fold/mod.rs:260": "public: openings per level",
        "akita-prover/src/protocol/prove/suffix.rs:252": "public: terminal point",
        "akita-prover/src/protocol/prove/suffix.rs:290": "public: terminal opening",
        "akita-types/src/eor_sites.rs:106": "public: EOR prefix",
        "akita-types/src/stage3_sites.rs:30": "public: Stage 3 setup bytes (offloaded only)",
        "akita-sumcheck/src/proof_stream.rs:132": "public: sum-check claim (prove_sumcheck)",
        "akita-sumcheck/src/proof_stream.rs:209": "verifier: sum-check claim",
        "akita-sumcheck/src/proof_stream.rs:247": "public: sum-check claim (prove_eq_factored_sumcheck)",
        "akita-sumcheck/src/proof_stream.rs:325": "verifier: sum-check claim",
        "akita-types/src/setup_claims/transcript.rs:99": "standalone setup-claim transcript, own channel, not at C1",
        "akita-types/src/setup_claims/transcript.rs:115": "standalone setup-claim transcript, own channel, not at C1",
        "akita-types/src/setup_claims/transcript.rs:132": "bind_outer_statement, absorbs into the outer proof stream only with a setup batch, none at C1",
        "akita-verifier/src/fold/verify.rs:202": "verifier bind_instance",
    }
    verifier = {site for site in found if site.startswith("akita-verifier/")}
    for site in sorted(found - verifier):
        print(f"   {site}: {classified.get(site, 'UNCLASSIFIED')}")
    print(f"   {len(verifier)} sites in akita-verifier: the verifier's own channel, which recomputes the prover's chain")
    check(found - verifier <= set(classified), "every absorb call site outside akita-verifier is classified")
    missing = set(classified) - found
    check(not missing, f"every classified site exists at the cited line (missing: {sorted(missing)})")

    print("Upper bounds on the public absorbs of one transcript (C1: one polynomial, one group per level, 6 folds and T).")
    cite("akita", "crates/akita-prover/src/opening.rs", 228, 228, "for (group_index, (commitment, digest))")
    cite("akita", "crates/akita-prover/src/opening.rs", 253, 253, "for (group_index, group_claims) in self.opening_claims.groups()")
    cite("akita", "crates/akita-prover/src/protocol/prove/fold/sumcheck.rs", 212, 215, "for stage_index in 0..product_count")
    cite("akita", "crates/akita-params/src/layout/digit_range.rs", 169, 177, "6 => &[2, 4],")
    for line in (239, 353, 404, 593, 804):
        cite("akita", "crates/akita-prover/src/protocol/prove/fold/sumcheck.rs", line, line, "akita_sumcheck::prove_")
    cite("akita", "crates/akita-prover/src/protocol/prove/opening_reduction.rs", 112, 112, "akita_sumcheck::prove_sumcheck")
    cite("akita", "crates/akita-prover/src/protocol/prove/fold/mod.rs", 115, 115, "prove_extension_opening_reduction")
    cite("akita", "crates/akita-prover/src/protocol/prove/suffix.rs", 233, 233, "prove_extension_opening_reduction")
    for line, name in ((766, "prove_stage1"), (825, "prove_stage2"), (855, "prove_stage3")):
        cite("akita", "crates/akita-prover/src/protocol/prove/fold/mod.rs", line, line, name)
    for name, count in PUBLIC_ABSORBS.items():
        print(f"   {count:3d}  {name}")
    public = sum(PUBLIC_ABSORBS.values())
    print(f"   U <= {public} public absorbs per transcript")

    print("Proof length of the honest proof at C1.")
    rows, scalars = plan_rows(C1_PLAN)
    proof_bytes = int(scalars["proof_bound_bytes"])
    check(proof_bytes == 75_163, f"C1 plan proof_bound_bytes = {proof_bytes}")
    cite("akita", "crates/akita-schedules/src/runtime.rs", 686, 700, "Conservative byte bound for the canonical Spongefish proof stream")
    cite("akita", "crates/akita-prover/src/protocol/fold_grind.rs", 111, 120, "expected_group.z_payload_bytes")
    cite("akita", "crates/akita-types/src/proof/tail_segments.rs", 42, 46, "payload.len() > group.z_payload_bytes")
    cite("akita", "crates/akita-pcs/tests/common/proof_size.rs", 10, 17, "which must match the model exactly")

    total, per_transcript, preview = digest_bound(proof_bytes)
    check(attempts() == 6_291_712, f"fold attempts of P_256: 256 (1 + 6 * 4096) = {attempts():,}")
    print(f"per transcript: {CONSTRUCTION_STEPS} + {proof_bytes:,} + {KEPT_ATTEMPTS} + {public} = {per_transcript:,} live steps")
    print(f"previews: {PREVIEW_STEPS} * {attempts():,} = {preview:,} steps")
    print(f"N_d <= 256 * {per_transcript:,} + {preview:,} = {total:,} = 2^{math.log2(total):.4f}")
    check(total == 50_721_536, "N_d <= 50,721,536 (exact integer)")
    check(total < 2**26, "N_d < 2^26")
    check(total * total < 2**52, f"eps_coll <= N_d^2 / 2^257 = 2^{2 * math.log2(total) - 257:.3f} < 2^-205 (exact: N_d^2 < 2^52)")
    return total


def hoeffding_tail(coords, var, upper, lower):
    getcontext().prec = 60
    v = Decimal(var)
    return Decimal(coords) * ((-(Decimal(upper) ** 2) / (2 * v)).exp() + (-(Decimal(lower) ** 2) / (2 * v)).exp())


def part2():
    print("\n## 2. G2: the L0 and L1 inputs of rho_0 and rho_1")
    rows, _ = plan_rows(C1_PLAN)
    facts = {}
    for lv in ("L0", "L1"):
        r = rows[lv]
        base_log, digits = map(int, re.fullmatch(r"base2\^(\d+)x(\d+)", r["inner"]).groups())
        pm1, pm2 = (int(x) for x in re.fullmatch(r"pm1:(\d+),pm2:(\d+)", r["chal"]).groups())
        lo, hi = (int(x) for x in re.fullmatch(r"\[(-?\d+),(-?\d+)\]", r["interval"]).groups())
        coords = int(r["A_width"]) * int(r["d_a"])
        digit_min, digit_max = -(1 << base_log) // 2, (1 << base_log) // 2 - 1
        facts[lv] = dict(rows=int(r["blocks"]), cell=max(-digit_min, digit_max), weight2=pm1 + 4 * pm2,
                         coords=coords, upper=hi + 1, lower=-lo + 1, src=r["src"], route=r["A_route"])
        print(f"{lv}: rows {r['blocks']}, positions {r['positions']}, inner base 2^{base_log} x {digits} (digits in "
              f"[{digit_min}, {digit_max}]), mask pm1:{pm1} pm2:{pm2}, A_width {r['A_width']} x d_a {r['d_a']} = "
              f"{coords:,} coordinates, interval [{lo}, {hi}], src {r['src']}, route {r['A_route']}")
    check(facts["L0"]["rows"] == 1024 and facts["L0"]["cell"] == 64 and facts["L0"]["weight2"] == 31 + 4 * 10
          and facts["L0"]["coords"] == 5_242_880, "L0: 1,024 rows, cell magnitude 64, squared mask weight 31 + 4*10, 5,242,880 coordinates")
    check(facts["L1"]["rows"] == 110 and facts["L1"]["cell"] == 4 and facts["L1"]["weight2"] == 31
          and facts["L1"]["coords"] == 524_288, "L1: 110 rows, cell magnitude 4, squared mask weight 31, 524,288 coordinates")
    check(all(f["src"] == "CanonicalCoefficientTable" for f in facts.values()),
          "L0 and L1 read a canonical (unpacked) source, so each cell is one balanced digit")
    check(all(f["route"].startswith("Linf") for f in facts.values()), "L0 and L1 are on the L-infinity A route")
    print("Code locations.")
    cite("akita", "crates/akita-algebra/src/ring/cyclotomic/decomposition.rs", 44, 47, "(field & mask).wrapping_sub(half_b) as Self")
    check(sorted({(x & 127) - 64 for x in range(1 << 16)}) == list(range(-64, 64))
          and sorted({(x & 7) - 4 for x in range(1 << 16)}) == list(range(-4, 4)),
          "the biased-digit map gives digits in [-64, 63] at base 2^7 and in [-4, 3] at base 2^3")
    cite("akita", "crates/akita-cpu-backend/src/sources/dense/ops.rs", 45, 49, "num_digits == fixed_fold_ntt::DIGITS")
    cite("akita", "crates/akita-cpu-backend/src/sources/dense/fixed_fold_ntt.rs", 17, 18, "pub(super) const DIGITS: usize = 4;")
    cite("akita", "crates/akita-cpu-backend/src/sources/dense/ops.rs", 75, 79, "BalancedDecomposePow2Params::new(num_digits, log_basis)")
    cite("akita", "crates/akita-cpu-backend/src/sources/dense/poly.rs", 475, 475, "pub(super) fn digit_planes_for")
    cite("akita", "crates/akita-cpu-backend/src/sources/dense/poly.rs", 528, 528, "balanced_decompose_pow2_i8_into_with_params")
    cite("akita", "crates/akita-cpu-backend/src/sources/dense/ops.rs", 67, 67, "self.digit_planes_for::<D>(num_digits, log_basis)")
    cite("akita", "crates/akita-challenges/src/challenges.rs", 461, 461, "pub fn embed_subring_positions(")
    cite("akita", "crates/akita-cpu-backend/src/sources/poly_helpers/decompose_fold_partitioned.rs", 412, 412,
         "pub(crate) fn element_partitioned_decompose_fold")
    cite("akita", "crates/akita-cpu-backend/src/sources/poly_helpers/decompose_fold_partitioned.rs", 432, 443,
         "ring_end.saturating_sub(ring_start).div_ceil(num_positions_per_block)")
    cite("akita", "crates/akita-params/src/schedule/profiles.rs", 37, 44, "Self::CanonicalCoefficientTable")
    cite("akita", "crates/akita-cpu-backend/src/opaque/recursive/commit.rs", 18, 20, "CanonicalCoefficientTable)) => {")
    cite("akita", "crates/akita-cpu-backend/src/opaque/recursive/witness/recursive_kernels.rs", 38, 38,
         "witness.committed.as_ref().unwrap_or(&witness.logical)")
    cite("akita", "crates/akita-params/src/schedule.rs", 22, 24, "absolute_level < 2 || num_chunks > 1")
    cite("akita", "crates/akita-params/src/layout/params/precommitted.rs", 529, 545, "OpeningMethod::SubringCoefficientPacking {")
    cite("akita", "crates/akita-params/src/layout/params/precommitted.rs", 538, 545, "None,")
    cite("akita", "crates/akita-challenges/src/sampler/mod.rs", 82, 84, "return Ok(Self::Unrestricted);")
    cite("akita", "crates/akita-challenges/src/sampler/stream.rs", 10, 11, "bits are the signs of the nonzero coefficients")
    cite("akita", "crates/akita-challenges/src/sampler/stream.rs", 16, 18, "every candidate is")
    cite("akita", "crates/akita-challenges/src/challenges.rs", 518, 535, "coeffs: crate::SparseChallengeCoefficients::from_slice(&challenge.coeffs)")
    cite("off", "pricing/security_published.txt", 10, 14, "num_polynomials: 1,")

    print("rho_0 and rho_1 recomputed: Hoeffding on each coordinate, union over coordinates and both tails.")
    cited = {"L0": Decimal("0.003279282600"), "L1": Decimal("0.000000001500")}
    for lv, f in facts.items():
        var = f["rows"] * f["weight2"] * f["cell"] ** 2
        rho = hoeffding_tail(f["coords"], var, f["upper"], f["lower"])
        check(rho <= cited[lv], f"rho_{lv[1]} <= {f['coords']:,} (exp(-{f['upper']}^2 / (2 * {var:,})) + exp(-{f['lower']}^2 / "
                                f"(2 * {var:,}))) = {rho:.12e} <= cited {cited[lv]}")


def part3():
    print("\n## 3. K5: the plan has no entry before fold 0's attempt nonce at C1 (M_0 = 0)")
    plan = "crates/akita-params/src/transcript_grinding/plan.rs"
    cite("akita", plan, 101, 101, "schedule.validate_nonterminal_opening_execution(claim_extension_degree)?;")
    cite("akita", plan, 104, 104, "let mut runs = Vec::new();")
    cite("akita", plan, 131, 135, "let mut predecessor_rounds = append_nonterminal(")
    cite("akita", plan, 202, 205, "if opening_method.requires_extension_opening_reduction(extension_degree)")
    cite("akita", plan, 207, 214, "sink.push(GrindingRun::fold_response(level))?;")
    cite("akita", plan, 484, 485, "A single claim draws nothing and has no plan entry.")
    cite("akita", plan, 492, 492, "if layout.requires_row_batch_challenge()")
    cite("akita", "crates/akita-params/src/layout/params/precommitted.rs", 28, 30, "matches!(self, Self::EvaluationTrace) && extension_degree > 1")
    cite("akita", "crates/akita-params/src/layout/opening_layout.rs", 137, 139, "self.num_total_polynomials() > 1")
    cite("akita", "crates/akita-params/src/schedule.rs", 662, 667, "validate_level_opening_execution(\n            0,")
    cite("akita", "crates/akita-params/src/schedule.rs", 757, 761, "requires subring coefficient packing")
    cite("akita", "crates/akita-types/src/transcript_grinding/replay.rs", 116, 129, "if entry.site != site || site.kind() != kind")
    cite("akita", "crates/akita-types/src/transcript_grinding/replay.rs", 212, 238, "fn grinded_ext_challenges")
    cite("off", "pricing/security_published.txt", 10, 14, "num_polynomials: 1,")
    print("So the first plan entry is FoldResponse { level: 0 }. A field challenge drawn before fold 0's nonce would have to "
          "consume an earlier entry (K2), and there is none, so M_0 = 0 at C1.")


def part4():
    print("\n## 4. W2: the Stage 2 oracle")
    stage2 = "crates/akita-verifier/src/stages/stage2.rs"
    cite("akita", stage2, 309, 310, "w_eval * (relation_weight + coefficient_packing_weight) + compression_oracle")
    cite("akita", stage2, 334, 338, "eq_val * w_eval * (w_eval + E::one())")
    cite("akita", stage2, 339, 342, "Ok(self.batching_coeff * virtual_oracle")
    cite("akita", stage2, 488, 491, "* binary_weight")
    cite("akita", stage2, 374, 377, "stage1.batching_coeff * stage1.range_image_evaluation")
    print("gamma (batching_coeff) multiplies eq~(r_v, x) w (w + 1) only; zeta_bin eq~_Ibin w (w + 1) enters through the "
          "compression oracle without gamma, as in (125).")


def part5():
    print("\n## 5. W3: preview, grind and commit")
    ps = "crates/akita-transcript/src/proof_stream.rs"
    cite("akita", ps, 960, 961, "pub fn new(state: &ProverChannel, nonce: u32) -> Self")
    cite("akita", ps, 967, 967, "detached.duplex_sponge_state = state.duplex_sponge_state.clone();")
    cite("akita", ps, 969, 969, "state.public_message_as(&NonceAtom::new(nonce), |nonce| nonce.word());")
    cite("akita", ps, 991, 991, "let start = sponge_fingerprint(&self.state.duplex_sponge_state);")
    cite("akita", ps, 935, 940, "if sponge_fingerprint(&state.duplex_sponge_state) != self.start")
    cite("akita", ps, 950, 950, "state.duplex_sponge_state = self.sponge;")
    replay = "crates/akita-types/src/transcript_grinding/replay.rs"
    cite("akita", replay, 378, 378, "send_nonce(self.state, counter);")
    cite("akita", replay, 393, 399, "|state, _bits| work.commit(state)")


def part6():
    print("\n## 6. G5: the archived planner patch and the reruns")
    patch = (OFF / "pricing" / "planner-probe.patch").read_text().splitlines()
    files = [l.split(" b/")[-1] for l in patch if l.startswith("diff --git ")]
    added = sum(1 for l in patch if l.startswith("+") and not l.startswith("+++"))
    removed = sum(1 for l in patch if l.startswith("-") and not l.startswith("---"))
    for f in files:
        print(f"   {f}")
    check(len(files) == 7 and added == 217 and removed == 16, f"planner-probe.patch: {len(files)} files, +{added}, -{removed}")
    defaults = [l for l in patch if "unwrap_or(1.0)" in l or "unwrap_or(0)" in l or "== 1.0" in l]
    for l in defaults:
        print(f"   {l.strip()}")
    check(any("== 1.0" in l for l in patch), "the cap multiplier returns the planner's cap unchanged when the factor is 1.0")
    rerun = HERE / "planner-rerun"

    def body(path):
        return [l for l in path.read_text().splitlines() if not l.startswith("planner_seconds")]

    pairs = (("C1_plan.tsv", OFF / "completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv", "W2_CAPMUL_4=1 W2_CAPMUL_5=1.1 W2_CAPMUL_T=1 w2_probe plan canonical"),
             ("factor1_plan.tsv", OFF / "completeness-v2/planner/L4x1_L5x1_Tx1.tsv", "W2_CAPMUL_4=1 W2_CAPMUL_5=1 W2_CAPMUL_T=1 w2_probe plan canonical"),
             ("published.tsv", OFF / "pricing/published.tsv", "w2_probe published"))
    for name, archived, command in pairs:
        check(body(rerun / name) == body(archived), f"rerun `{command}` equals {archived.relative_to(OFF)} apart from planner_seconds")
        check((rerun / (name.rsplit(".", 1)[0] + ".exit")).read_text().strip() == "exit 0", f"rerun {name} exited 0")
    sched = lambda path: [l for l in path.read_text().splitlines() if re.match(r"(L[0-5]|T)\t", l)]
    check(sched(rerun / "factor1_plan.tsv") == sched(rerun / "published.tsv"),
          "at factor 1.0 the patched planner plans exactly the schedule rows of artifacts/schedules/fp32_dense.aks")
    c1, f1 = sched(rerun / "C1_plan.tsv"), sched(rerun / "factor1_plan.tsv")
    diff = [(a, b) for a, b in zip(c1, f1) if a != b]
    check(len(c1) == len(f1) and len(diff) == 1 and diff[0][0].startswith("L5\t") and "cap=1603011704" in diff[0][0]
          and "cap=1457283367" in diff[0][1], "C1 differs from the published schedule only in the L5 cap, 1,457,283,367 to 1,603,011,704")


def main():
    part1()
    part2()
    part3()
    part4()
    part5()
    part6()
    print("\nall checks passed" if not FAILS else f"\n{len(FAILS)} FAILED")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
