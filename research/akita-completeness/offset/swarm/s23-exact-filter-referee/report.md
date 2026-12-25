Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

## Verdict: SOUND WITH CHANGES

Soundness survives the exact filter with no new error term and no changed constant. The changes are text and specification only (listed at the end); nothing in Theorem F's proof breaks.

## Errors and discrepancies found (put first, as asked)

1. **Paper vs code: the accepted family is not the same set, and the paper does not pin it down.** [read] [run]
   - The paper defines the filter as the fixed-point predicate of Appendix H, not as {ρ ≤ Γ}. Lines 9454-9459: "If L = ‖c‖1 and r = Lε ... the fixed-point predicate accepts exactly when U_k ≤ T²∆²". Lines 9562-9567: "we take ν = 48 and the conservative error bound ε = 4 ... For d = 128 ... r = 124".
   - The code uses the computed `eps_root`, not 4: `let r = l1 * self.eps_root;` (`op_norm.rs:218`). The constant 4 appears only in the certificate check (`config.rs:57-62`, `strict_threshold_contains_shrunken_subset`). The exact port gives `eps_root = 1` at (d, q) = (128, 48), so the code runs r = 31.
   - Consequence: code-accepted ⊋ paper-literal-accepted. All 47 challenges of `annulus/witness.json` are accepted by the code at one shift and rejected by the paper's literal predicate (r = 124) at that shift [run: `/tmp/akita-referee/check4b.py`, 47 of 94 disagreements].
   - The paper also leaves the tables free ("Choose signed integer tables ... satisfying"), so its C^fp_T is implementation-defined on the band, while (188) is defined on "the exact family the verifier samples after every witness-independent filter" (line 5679).
   - Not a soundness error: every such set satisfies the sandwich (290). It is a finding for the author, and an argument for the exact filter, which is the only canonical choice.
2. **The code's own module header states the exact filter.** `op_norm.rs:1,10`: "Exact operator-norm acceptance predicate `gamma_D(c) <= T`" and "`accept(c) iff gamma_D(c) <= T`". The implementation rejects the band instead (`accept_strict_parts`, line 232).
3. **slice17's separation claim is right in its conclusion but unproved as written.** "Nonzero" was asserted without argument, and "degree 64" is not always true (the degree divides 64). The proof is below (item 4); the bound 792^-63 stands.
4. **The band is two-sided.** The task text describes it as "13 − 31·2^-48 to 13". The coded `Indeterminate` band also covers candidates with ρ slightly above 13, which both filters reject, and its lower edge is phase dependent (31 to 43.8 units of 2^-48, slice17).

## Evidence per item

### 1. Every use of the challenge set

- **Norm bound: only ≤ Γ, never strict, no margin.** [read]
  - Line 1374: "Acc_Γ ... accepts only challenges with ‖c‖mul,2 ≤ Γ".
  - Corollary 10.26, line 5269: "each folding challenge c satisfies ... ‖c‖mul,2 ≤ Γ"; proof line 5280: "the challenge differences have norms at most 2κ1, 2Γ, and 2κ2".
  - Corollary 10.35(ii), line 5595: "every accepted challenge has multiplication-operator norm at most Γ ... η²_A,2 = 64Γ²S_max".
  - (182), line 5409: "K_mul,2,term = 2Γ_term ... η_A,term,2 = 64Γ²_term S_max,term".
  - Theorem H.1, line 9470: "C^fp_T ⊆ {c ∈ C0 : ρ(c) ≤ T}"; line 9480: "The second is the security property".
  - soundness-final.md uses 13 only as 64·13²·S_max (lines 828, 938, 940, 941) and compares radii to keys with ≤ (P18, line 657). The bucket lookup is "least supported power-of-two bucket ≥ C2" (paper line 9322). The L5 radius has 1.444% room below 2^44 from the cap, not from any slack below 13.
- **Invertibility of differences: independent of the filter.** [read] [argued]
  - Lines 1364-1368: a difference has ‖c̄‖∞ ≤ 2c_max and is invertible "once 2c_max < q^(1/s_split)/√s_split". This is a property of the base family.
  - Line 9571: "Pairwise differences remain invertible because the filter only removes elements from the base family". The exact set is still a subset of the same shell, so the sentence still applies.
  - q = 2^32 − 99 ≡ 5 (mod 8), s_split = 2, bound about 46,340 against 2 [argued, not run].
  - Line 3782 (last-block recomputation) and line 5425 (terminal extractor) use only "short nonzero element ... hence a unit".
- **Set size and error terms: every term moves down or stays.** [read] [argued]
  - (188), line 5689: ε_cw,h = Σ W_h,g/|C^acc_h,g|; (183): ε_term = B_term/|C^acc_term|. Both are 1/|C| terms and the set grows.
  - There is no collision-type or birthday-type term in the challenge family in (183) or (188) to (194).
  - ε_int = 2^-114.48 depends on |C^acc| at L4, L5, T only through 8/|C|, 7/|C|, 5/|C| (soundness-final.md line 648), bracketed by the certified floor 2^128 and the shell (lines 638, 642). The exact set lies in the same bracket, so the printed interval [2^-114.4809, 2^-114.4793] is unchanged. 69.70% of ε_int is the k_ring term over |E| (line 649), which does not read the challenge set.
  - The floor still holds: Theorem H.2 gives Pr[ρ < τ_T] ≥ p0, and {ρ < τ_T} ⊆ {ρ ≤ 13} trivially, so |C^acc| ≥ |C0|·p0 = 2^128.563. The left inclusion of Theorem H.1 and the code's shrunken-subset check are no longer needed for it.
  - Lemma 10.1 (output uniform on C^acc), Lemma 10.2 ("if membership in each C^acc_u is efficient", line 4296) and E2's a_r,u = 1 − (1 − α)^L (line 3994): the exact predicate is deterministic, witness independent and efficient; α only grows.
  - The code's `set_bits` for a filtered family is the certified exponent 128 (`stream.rs:214`), unchanged.
- **Extractor norm bounds tied to the coded threshold: none.** No step multiplies by τ_T, by 13 − h/2^48, or by any slack. Lemma K.7 (line 10186-10188, completeness only) uses "multiplication norm at most Γ".

### 2. What the paper specifies; Γ for fp32

- The paper specifies the fixed-point predicate of Appendix H (see finding 1), with the guarantee ≤ Γ non-strict. It does not define the family as {ρ ≤ Γ} or as {ρ < Γ}.
- So the exact filter is not the paper's protocol either. It is a third member of the sandwich (290), the largest one. The paper's theorems apply to it verbatim, because they use only: witness-independent deterministic predicate (line 1374), right inclusion of (290), and a cardinality floor.
- Γ: Table 12, line 9522: d = 128, counts (31, 0), T = 13, h = 351, log2(|C0|p0) = 128.563. Code: `D128_SELECTIVE_L2 { threshold: 13, fractional_bits: 48, root_coordinate_error_units: 4, rounding_margin_units: 351 }` (`config.rs:57-62`). The catalog row uses it at L4, L5 and T (radii 64·13²·S_max). The paper's fp32 schedule text itself never prints "Γ = 13"; only Table 12 does [read: search of the paper].

### 3. Prover and verifier symmetry

- Both sides derive challenges through one function. [read]
  - Verifier: `akita-verifier/src/fold/challenges.rs:29-31` and `fold/terminal.rs:140` call `draw_fold_challenges` and reject on `None` (`.ok_or(AkitaError::InvalidProof)`).
  - Prover: `akita-prover/src/protocol/fold_grind.rs:106, 140`, same call, then checks preview equals live replay.
  - Both reach `SparseChallengeStream::decode_with` → `accept_strict_parts` (`sampler/stream.rs:391`).
- No verifier check re-tests the norm. `SparseChallenge::validate_dyn` (`challenge.rs:89`) checks lengths, positions, nonzero coefficients and duplicates only; a search of `akita-verifier/src` finds no operator-norm test.
- So the change is a consensus change (challenge derivation differs on band candidates, and every later candidate index in that pool shifts) with no asymmetry, provided both sides ship the same predicate.

### 4. The separation bound: correct, and there are no equality cases

- **Nonzero.** [argued] Let b(X) = 169 − c(X)·c(X^-1) mod (X^128 + 1), an integer polynomial of degree below 128. If b(ω) = 0 at one root ω, then Φ_256 = X^128 + 1 (irreducible over Q, the minimal polynomial of ω) divides b, so b = 0. But the constant coefficient of c(X)c(X^-1) mod (X^128 + 1) is Σ c_i² = 31, so b has constant coefficient 138. Hence |c(ω)|² ≠ 169 at every root, for every weight-31 ternary c.
  - Equivalent check: equality at one embedding forces |c(ω_k)|² = 169 at all, but their mean is 31.
  - So {ρ ≤ 13} = {ρ < 13} on the shell. The "≤ versus <" question is empty, and the exact test has no tie to break.
  - The same holds for the d = 64 family: Σ c_i² = 31 + 4·11 = 75 ≠ 324.
  - A tie is possible in general (a single coefficient m at T = m; the code's unit test `unit_coefficient_has_unit_norm` shows it), so the specification should state the no-tie fact for the two shipped families and not rely on it elsewhere.
- **Bound.** [argued] β = 169 − |c(ω)|² lies in the ring of integers of K⁺ = Q(ζ_256)⁺, degree 64. N_{K⁺/Q}(β) is a nonzero integer, the product over the 64 real embeddings of 169 − X_k with X_k = |c(ω_k)|², one k per conjugate pair. 0 ≤ X_k ≤ 31² = 961 gives |169 − X_k| ≤ 792. So |β| ≥ 792^-63 = 2^-606.7. slice17's figure is right.
  - It can be tightened: Σ_k X_k = 64·31, so by AM-GM the other 63 factors have product at most about 198^63, giving |β| ≥ about 2^-481 [argued, not needed].
- **Precision.** [argued] With F fractional bits and table error e ulp, the error in |c(ω)|² is at most about 2·(|R| + |I|)·31e·2^-F ≤ 2^11.5·e·2^-F. F = 640 leaves about 21 bits for e. "640-bit" must mean 640 fractional bits with certified table error, not 640 bits total.
- **Run.** [run: `/tmp/akita-referee/check4b.py`, integer arithmetic at 640 and 1,800 fractional bits, roots by half-angle integer square roots]
  - All 47 witnesses, at both recorded shifts, have ρ < 13 with 169 − ρ² ≥ 2^-38.6, so the exact filter accepts them at every shift.
  - For 5 random shell elements the product of the 64 conjugates is an integer to within 2^-1345, of about 452 bits, and the mean of X_k is 31.
- **How the exact test must treat the band.** An evaluation at 640 fractional bits can never return "undecided" on these two families. The specification should define acceptance mathematically and require an implementation to treat an undecided result as an internal error, not as a reject, so that a faulty implementation cannot silently fork.

### 5. Other dependence on the coded filter in soundness-final.md

- R1 to R11 and E0 to E6: none mentions the filter. E6 (A2) and the terminal rule say only "every fold-challenge sampler succeeds".
- P14, line 601: "Conditions E1 challenge families, E2 fold-challenge samplers ... unchanged against the published protocol. Offsets are not challenges." False as written once the filter is edited.
- P17, line 627: "|C^acc| (offsets are not challenges)" and line 414 "the same ε_int(sch) as an expression and in value". The expression is the same; the value of three fold terms moves down inside the stated bracket.
- "Published" is defined (line 52) as "the unedited protocol on that row, as the code at that revision runs it", and "the edit" as "variant Q plus F′ under R1 to R11" (Names). The filter change is a third component.
- Note on E2 (line 605) and finding 1 of Section 13 (pooled message, Lemma 10.14(ii) not proved): unaffected, the same open point for any predicate.
- Section 10 red-team direction 7 (`swarm/s17-redteam-soundness/report.md:40`) rests on "a filter is a witness-independent predicate on C (paper line 1360)": still true.
- Section 11.3: both implementation arms ran the coded filter. The exact filter is not implemented.
- soundness-final.md nowhere states where 13 comes from (no mention of Theorem H.1, of the operator norm, or of a trust premise on the predicate). Under either filter that premise should be written.

## Wording changes needed (not made)

### soundness-final.md
- **Header (lines 7 to 19) and Section 0 Names.** Change "The edit consists of variant Q (inner offsets) and variant F′ (response offsets) under requirements R1 to R11" to add a third component, the exact challenge filter, under a new R12. Add to "What is and is not implemented": the exact filter is not implemented in either arm.
- **Section 1, new subsection (for example E7, or inside E5).** "At L4, L5 and T a candidate c of the weight-31 ternary shell in Z[X]/(X^128 + 1) is accepted if and only if ρ(c) = max_ω |c(ω)| ≤ 13. No shell element has ρ(c) = 13, so this equals ρ(c) < 13. The pool layout, candidate order and run-out rule are unchanged. This replaces the fixed-point predicate of `op_norm.rs` (`accept_strict_parts`), which rejects candidates it cannot decide."
- **Section 2, new R12.** "The verifier and the prover MUST decide ρ(c) ≤ 13 exactly. An implementation MAY use the fixed-point test first and MUST decide the undecided band with an evaluation of at least 640 fractional bits and certified table error; that evaluation cannot be undecided, since |169 − |c(ω)|²| ≥ 792^-63. An undecided result MUST abort and MUST NOT be read as reject." Extend R10 (and E5) so the schedule digest and PROTOCOL_VERSION 9 bind the filter definition; the paper's Chal_g already "specifies ... every filter" (line 2425).
- **Section 3 table, line 414.** Replace "the same ε_int(sch) as an expression and in value (P17)" by: same expression; the fold terms at L4, L5, T are evaluated on the exact family, which contains the published one; the bracket 2^-114.4809 to 2^-114.4793 is unchanged.
- **P14, line 601.** Replace "unchanged against the published protocol. Offsets are not challenges." by: E1 holds for the exact family: cardinality at least 2^128.563 by Theorem H.2, since {ρ < τ_T} ⊆ {ρ ≤ 13}; pairwise differences invertible as for any subset of the shell (lines 1364 to 1368, 9571). E2 as before.
- **P17, lines 627 and 642.** Replace "|C^acc| (offsets are not challenges)" by: |C^acc| at L0 to L3 unchanged; at L4, L5, T it is the exact family, at least the published one, so each fold term is at most the published term. In the table row keep "certified ≥ 2^128 and at most the shell".
- **P18 / Section 9.** Add one sentence: the radii 64·13²·S_max use only ρ(c) ≤ 13 for accepted c (Corollaries 10.26 and 10.35(ii)), which the exact filter gives by definition; the paper's Theorem H.1 is no longer the source.
- **Section 11 (established / not established) and 11.3.** Add the trust premise "the implemented predicate equals {ρ ≤ 13} on the shell", the separation bound as [argued, not in Lean], and that no run exercises the exact branch; the 47 shell elements of `lean-plan/annulus/witness.json` are test vectors that the exact filter accepts at every shift and the coded filter rejects at some.
- **Section 13.** Drop "None of these is caused by the edit" for a new item, or add it as item 9: the paper's predicate (ε = 4, r = 124), the code's predicate (eps_root = 1, r = 31) and the code's own header ("accept(c) iff gamma_D(c) <= T") are three different accepted families; the code's is not invariant under X^v (slice17); the exact set is the canonical one.

### completeness-final.md
- **Implementation status (line 9) and Section 9.** Add the exact filter to the list of unimplemented parts. "Every code citation of this note is to the unedited revision" needs the caveat that the filter citation supports the pool structure only.
- **Section 1.3 (cited results) and the premises of Section 8.1 (line 649), and line 793.** Replace "g_k, the law on I and (31/128)·Id from `orbit.md`, `l5.md` and `ledger.md`" by the law on O = {ρ ≤ 13} from `lean-plan/MaskLawExact.lean` (`maskLawExact_L4`, `_L5`, `_T`, `outerMasks_isotropic`), with g_8 = g_7 = g_5 = 1 − 2^-79 and no annulus premise.
- **Section 2.1 (F′ by reference).** Add the filter row, pointing to the new soundness-final.md subsection and R12.
- **L11 (line 535).** Replace "uniform on the acceptance set, with G_h, g_k and (31/128)·Id at L4, L5 and T" by "uniform on O = {ρ ≤ 13}, which is invariant under X^v and X ↦ X^u; (31/128)·Id and g = 1 − 2^-79 are proved in Lean". Add the trust premise "the predicate equals {ρ ≤ 13} on the shell" in place of the sandwich. The run evidence there ("used masks have operator norm ≤ 12.9992 and skipped in-range candidates ≥ 13.0163") shows no logged candidate was in the band, so the logged runs are identical under both filters; say so.
- **Section 7 table (lines 626, 629, 631).** T_4ex, T_5ex, T_Tex are marked "cited g_8 / g_7 / g_5". Either keep the printed rows as upper bounds, stating that each must be re-proved for the exact filter (slice19 lists `Row4ex`, `Row5ex`, `Row5inS` and `L4Ratio` as still needed; only `rowTexExact` is proved), or reprint with the slice19 values. B ≤ 0.451487605665 may stay only after those rows are re-proved; slice19's 0.395 is floating point and is not a certificate.

## Residual risks, one line each
- The exact branch fires about once per 10^11 candidates (slice17's figure, not re-measured here), so random testing never reaches it; it needs the fixed vectors above, including candidates with ρ just above 13.
- The separation bound is argued and run on samples, not in Lean; the Lean model's `Outer` is defined over the reals and does not depend on it, so only the implementation premise does.

Files: `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/soundness-final.md`, `.../offset/completeness-final.md`, `.../offset/lean-plan/reports/slice17-annulus.md`, `.../offset/lean-plan/reports/slice19-masklawexact.md`, `.../offset/lean-plan/annulus/opnorm_port.py`, `.../offset/lean-plan/annulus/witness.json`, `/tmp/akita-w2/akita/crates/akita-challenges/src/sampler/op_norm.rs`, `/tmp/akita-w2/akita/crates/akita-challenges/src/sampler/stream.rs`, `/tmp/akita-w2/akita/crates/akita-challenges/src/config.rs`, `/Users/nicostudio/develop/Nightstream/external/akita-completeness-research/refs/akita.txt`. Scratch written: `/tmp/akita-referee/check4.py`, `/tmp/akita-referee/check4b.py` (the second is the one that ran to completion). Nothing else was written.
