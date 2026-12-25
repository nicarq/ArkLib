# Public offsets before digit decomposition

Research note, 23 December 2026. Status then: a design with its core lemmas checked in Lean and its energy budget closed at the published caps, with two range tests open. Nothing here changes either implementation.

## Status on 24 December 2026

This note records the first round. The design and the numbers below were superseded. Read these in order.

1. [completeness-final.md](completeness-final.md): for a request chosen without access to the oracles, the honest prover of the edited protocol at configuration C1 outputs a proof except with probability at most 2^-162.050187, below 2^-162.05, and the verifier accepts every proof it outputs. The figure counts side-digest evaluations on proof-of-work search copies as the code performs them; an implementation that skips them gets 2^-162.050939. From the codec bound alone, without the C1 challenge plan, the error is below 2^-129. Proved under a model premise, seventeen code layout facts, five codec facts and cited constants. For requests chosen after oracle queries, its Section 8.2 gives a bound for committing adversaries with a factor Q + 1; that section is not refereed, and requests outside that class get no useful bound. Appendices: [completeness-v2.md](completeness-v2.md) and [hr.md](hr.md).
2. [soundness-final.md](soundness-final.md): the edited protocol's knowledge-error bound equals the paper's (210) plus its existing digest term, for the direct fp32 schedule, relative to the paper's quoted results.
3. Referee reports: [referee-v2-a.md](referee-v2-a.md), [referee-v2-b.md](referee-v2-b.md), [referee-soundness.md](referee-soundness.md), [referee-completeness.md](referee-completeness.md). They cover the versions before the two final documents.
4. Swarm reports: [swarm/](swarm/), twenty workers on the two final documents, with the binding decisions in [swarm/DECISIONS.md](swarm/DECISIONS.md). No theorem broke; the text changes they list are merged into completeness-final.md. The completeness referee of the swarm (s05) has not read the merged revision.

**Update of 25 December 2026.** The two final documents were revised again; [fixes-final/CHANGES-2.md](fixes-final/CHANGES-2.md) lists every change with its reason.

5. **Lean.** [lean-plan/](lean-plan/) holds a Lean model of the fold chain and the proofs of its rows. All thirteen row statements and the derivation are accepted by Lean in separate files. `theorem81_final` (`lean-plan/Theorem81.lean`, `lean-plan/assembly/check.sh`) is accepted with no row hypothesis, in one module chain over one copy of the model; two from-scratch runs exit 0. The plain statement is `lean-plan/assembly/STATEMENT.md` and its audit is `lean-plan/reports/audit-final-statement.md`. The theorem is the abort bound of Theorem 8.1 for that model, with the exact filter. Acceptance (Theorem 3.10) remains a written proof with machine-checked algebra. The trust boundary is in completeness-final.md, section "Lean status": hash functions as independent random functions, abstract message contents and an absorb-count hypothesis, model-against-code fidelity by run-based audits, a filter that is not implemented, a non-adaptive request, and a Fiat-Shamir oracle idealised by construction.
6. **Exact challenge filter.** The specification now accepts a fold challenge at L4, L5 and T exactly when its operator norm is at most 13 (soundness-final.md E7 and R12). With it the per-chain bound is B_exact = 0.395613374350 in place of 0.451487605665, and the completeness error keeps the bound 2^-162.050187, because the proof-of-work term dominates. The earlier filter statement is kept as a conditional alternative: it rests on an annulus premise that Lean does not prove. The referee read of soundness ([swarm/s23-exact-filter-referee/report.md](swarm/s23-exact-filter-referee/report.md)) finds no new error term. The exact filter is not implemented.
7. **Implementation.** The edit without the exact filter now runs as one piece at 30 variables, inner offsets included ([swarm/s22-inner-offsets/report.md](swarm/s22-inner-offsets/report.md)). Verify time is about 46 ms against 8 ms unedited. Not implemented: the exact filter and the restart on a zero tensor factor.

What changed since this note was written:

- The edit offsets the fold responses z_2 to z_5 as well as the decomposed field values, with independent offsets from SHAKE256 keyed by a side SHA3-256 digest of the absorbed messages.
- The prover restarts from the next L0 nonce when a later stage exhausts, for at most 256 root phases.
- The schedule is the published one except that the L5 norm cap is raised by a factor 1.1. The planner maximum (73,231 bytes, the catalog row at 999b59f0) and the parser bound (75,163 bytes) are unchanged by the edit, and the planner's security bits are unchanged. The edit adds no message; measured proof sizes are in completeness-final.md, under "Numbers" (Size) and in Section 9 (Sizes). With the response offsets only, proofs are about 70,750 bytes with or without them on six non-zero inputs, and 70,730 bytes on the all-zero input, whose unedited baseline is 68,505 bytes in one arm and 68,507 in the other. With the inner offsets as well (measured on 25 December, s22), the proofs are 70,726, 70,767 and 70,758 bytes on three non-zero inputs, within −62 to +43 bytes of the unedited proofs, and 70,727 bytes on the all-zero input.
- The unchanged prover was run on 59 structured admitted transcripts and none came close to failing ([runs/results.md](runs/results.md)). The claim in "Why a new direction" below that structured inputs defeat the heuristic holds for hand-set stage inputs only.

Labels: **Lean** (checked by `lean/OffsetDigits.lean`), **exact** (rational arithmetic in `budget/budget.py`), **planner** (run of the Akita planner at revision `pricing/planner-revision.txt`), **measured**, **argued**, **guess**.

## Why a new direction

Every earlier note in this archive holds one premise fixed: the honest prover keeps the first admitted nonce and the protocol does not change. Under it, completeness needs the chance of reaching a bad stage input, for every admitted request, and that term is still open at L3 and absent at L4, L5 and T ([ledger](../../../../akita-l3-column-marginal/research/akita-completeness/ledger/ledger.md) in the other copy of the archive).

Two facts say the premise is the obstacle.

1. **Structured inputs defeat the digit heuristic.** If the cells feeding a response are multiples of b/2, the response's low digit is forced into {0, −b/2}. Its mean square is b²/8 or b²/4, against the b²/12 that premise (340) of the paper assumes. The other copy of the archive already holds such stage inputs with energy below the proved threshold whose successor is above the next threshold on every draw (`l5scope/l5.md:185-192` there, measured). Whether an honest run reaches them from an admitted request is unknown.
2. **The certified routes in the paper are too expensive.** Planner runs give +18,156 bytes for Corollary K.10 and +31,892 for Corollary K.9. A tightened variant gives +7,904 (planner, `pricing/runs/`). The target is under 5,000.

Cap slack is cheap once the digit mean is right: all three late caps ×1.1 cost +206 bytes and ×2 cost +2,102 (planner, `pricing/fixed_caps.tsv`). The cost of rigor sits in the worst-case digit mean.

## The design

**Offsets.** Before a value is decomposed into balanced base-b digits for the next level, the prover adds a public offset drawn from the random oracle, and the verifier subtracts it in the recomposition row.

- For a value x in Z_q (partial openings, commitment images, compression outputs): decompose x + u mod q with u uniform mod q.
- For an integer response z at depth 2: decompose z + u with u uniform on [−b/2, b/2).
- Offsets are independent across coordinates, drawn from a seeded hash stream. Table-structured offsets were rejected in review: the commitment row needs the setup matrix applied to the response offset, which reads every offset, and shared table entries correlate the carries.

**Look-ahead.** At each stage the prover takes the first nonce whose response is admitted and whose successor input passes a test the prover computes (energy thresholds, and per-position energy where the next range test needs it). The verifier checks only the nonce width and the proof of work (`replay.rs:589-602`), so this needs no change to the verifier or the proof format.

## What is proved

**Digit lemmas (Lean).** For every integer x and every even base b, over a uniform offset u in [−b/2, b/2):

- the low digit of x + u is uniform, so its mean square is (b² + 2)/12 (`twelve_mul_sum_lowDigit_sq`);
- the top part takes two adjacent values and its mean square is at most x²/b² + 1/4 (`sum_top_sq_le`);
- with two-table offsets, distinct coordinates are independent and their low-digit energies are uncorrelated (`card_offsetPair`, `energy_product`). The design now uses independent offsets, for which this is immediate.

Check: `MATHLIB_PACKAGES=<ArkLib>/.lake/packages bash lean-check.sh offset/lean/OffsetDigits.lean`, exit 0, eleven theorems, axioms `propext`, `Classical.choice`, `Quot.sound` only (`lean/check.log`).

**Energy budget (exact).** With offsets, the mean energy of each stage input has a bound that holds for every input:

| Stage input | Rigorous mean bound | Real prover, dense inputs (measured) | Planner model |
|---|---:|---:|---:|
| S_4 | 23,533,051 | 23,484,000 | 23,696,384 |
| S_5 | 44,476,455 | 44,380,400 | 44,498,944 |
| S_T | 34,627,629 | 34,489,200 | 34,668,544 |

The rigorous bound is below the planner's own model at every stage. With the archive's proved one-attempt norm bound and a look-ahead threshold per stage, one attempt succeeds on the energy tests with probability at least **0.0217** at the published caps, so a stage exhausts 4,096 tries with probability at most 2^-128.2. With all caps ×1.1 (+206 bytes) the figure is 0.107 and 2^-633.

## What does not close yet

The coefficient-range tests, at the published intervals (exact, `budget/budget.md`):

- **L3.** The union bound over 65,536 coefficients is 2.02 at [−529, 496]. A Gaussian estimate gives 0.95 expected exceedances (guess). Widening the top digit to [−17, 17] gives 0.2006.
- **L5.** The range charge is 0.29, larger than the energy margin. It comes from dividing by the certified acceptance of the challenge filter seven times (0.48⁻⁷ ≈ 170). The measured acceptance of 0.792 would give 0.008.

Two repaired scenarios close on paper. Scenario B (L3 top digit [−17, 17], L5 cap ×2 at 0 bytes) gives 0.027 per attempt and 2^-159.8 per stage. The L3 alphabet change is not priced; the review guesses 600 to 900 bytes.

## Soundness review

A hostile review (argued, not independently verified) finds the change sound with these modifications, at 0 proof bytes or at most 384:

1. independent offsets from a seeded stream;
2. the offset on a commitment image derived before the commitment is absorbed, and bound wherever a commitment is compared across occurrences, or weak binding fails (paper lines 5209-5210, 5244-5250);
3. the commitment row and the fold row gain target terms for the response offset;
4. the exact norm check runs on shifted limbs so it still certifies the true response norm;
5. the prover shrinks its admitted interval by the offset range in place of a wider top digit;
6. offsets at L2 as well, because S_3 is built there.

The terminal never decomposes its response, so no response offset applies at T. Verifier time rises by an estimated 5 to 10% (guess).

A simpler variant came out of the review and is not yet analysed: offsets only on the Z_q values. Each challenge has 31 odd terms and is a unit modulo a power of two, so the offset cells randomize the response low digit. That is exact at L5 and statistically close at L3 and L4.

## Open, in order

1. **L3 range.** A sharper rigorous tail than the chord bound (the per-coefficient law under uniform cells is an explicit convolution), or price the wider top digit.
2. **L5 range.** A tighter certified acceptance for the challenge filter, or a proof that avoids the α⁻⁷ loss, or accept the L5 cap ×2.
3. **Every-input range charges.** R3 and R5 above are computed at a mean configuration. They need the per-position energy look-ahead and independent offsets drawn per attempt.
4. **L2.** Offsets at depth 3 and the L2 look-ahead are not analysed.
5. **Soundness.** Write the modified rows and re-prove weak binding and one-fold extraction with offsets.
6. **Measure.** Patch the buildable prover and record pass rates on dense, sparse and b/2-structured inputs.
7. **The unchanged protocol.** Decide whether an admitted request can reach a b/2-structured stage input. A yes shows premise (340) fails on a reachable history.

## Files

| Path | Content |
|---|---|
| `lean/OffsetDigits.lean`, `lean/check.log` | digit lemmas and the checker output |
| `budget/budget.py`, `budget.log`, `budget.md` | layout, means, one-attempt success, range charges |
| `pricing/` | planner runs, the probe patch and its revision, per-stage byte tables |
| `review/numbers.py` | arithmetic of the soundness review |
| `proto/` | the two digit-energy simulations |
