# Plan: the completeness claim of F′ at C1 in Lean

Base commit b58160461. Lean 4.36.0 with the ArkLib Mathlib (ArkLib `deda46959`). 24 December 2026.

Labels: [Lean] checked by Lean here, [exact] exact arithmetic, [run] a program run, [read] read in a source, [argued], [guess].

## 0. Summary

- **Two scopes.** S1 proves Theorem 8.1's abort bound for a Lean model of the fold chain, with every numeric row checked in Lean. S2 proves completeness of a full Lean definition of the Akita protocol in ArkLib, including Theorem 3.10.
- **S1 is achievable.** About 14,000 to 22,000 new lines and 250 to 350 theorems [guess]. It answers what the author asked for: the paper's heuristic is about how the witness is distributed across folds, and S1 replaces it with a machine-checked bound.
- **S2 is not achievable by this project alone.** ArkLib has no Lean definition of the Akita protocol [read]. S2 needs one, about 30,000 to 50,000 more lines [guess], and its design belongs to upstream (issue #1378).
- **The bar as stated needs S2.** "The completeness claim is fully proved in Lean" is S2. S1 proves the abort bound for a model, and leaves acceptance (Theorem 3.10) and the link from the model to the protocol and the code outside Lean. The owner must decide whether S1, described as what it is, meets the bar.
- **Feasibility test passed.** The technique for the hardest numeric rows (exact convolution laws) works in the Lean kernel at the size of an L5 coefficient: `PackedConv.lean`, exit 0, no `sorry`, no `native_decide`, standard axioms only [Lean].
- **New in Lean here.** ε(0) ≤ 2^-162.05 with the fractional exponent (`Target.lean`, `eps_le_rpow`) [Lean], given the constants B, 6,419,200, 91,652,480 and N_d as numbers.
- **Slack.** B^256 stays below 2^-164 for every B ≤ 0.64 (256·log2 0.64 = −164.8) [exact to the digits shown]. The proved B is 0.4515. So the rows can lose 0.18 in total without changing the headline, which ε_pow dominates. A weaker lemma that is easier to formalise is acceptable in several places.

What I did not read: completeness.md, soundness-final.md, the archive notes orbit.md, annulus.md, range.md, l5.md and ledger.md beyond the passages quoted in the three notes I read (completeness-final.md, completeness-v2.md, hr.md), the bodies of `Accept.lean` and `OffsetDigits.lean` beyond their declaration lists, and the code of the fork's PRs. Classifications of leaves that rest on those sources are marked [guess].

## 1. The target theorem

### 1.1 S1 statement (checked: `Target.lean`, exit 0)

```lean
structure FoldChainModel where            -- PLACEHOLDER, slice M1
  Request : Type                          -- admitted requests with the data that 𝒢 fixes
  Pre : Type                              -- oracle answers outside every root phase
  Phase : Type                            -- answers of one root phase
  Proof : Type
  [fintypePre : Fintype Pre] [fintypePhase : Fintype Phase]
  run : Request → Pre → (Fin 256 → Phase) → Option Proof    -- P_256; none is abort

def AbortBoundIdeal (M : FoldChainModel) : Prop :=          -- model M*
  ∀ x : M.Request, ...,
    uniformPr (M.Pre × (Fin 256 → M.Phase)) (fun ω => M.run x ω.1 ω.2 = none) ≤ B ^ 256 + epsPow

def AbortBound (M : DerivedChainModel) : Prop :=            -- model M, Theorem 8.1 at M_0 = 0
  ∀ x : M.Request, ...,
    uniformPr (M.Pre × M.Derive × (Fin 256 → M.Phase))
      (fun ω => M.runDerived x ω.1 ω.2.1 ω.2.2 = none) ≤ B ^ 256 + epsPow + epsSamp + epsColl

theorem eps_le_rpow : B ^ 256 + epsPow + epsSamp + epsColl ≤ (2 : ℝ) ^ (-(16205 : ℝ) / 100)   -- proved
```

- **Probability space.** The uniform law on a finite product: one coordinate per oracle answer that P_256 can read, indexed by root phase, stage, attempt, site and coordinate. This is lazy sampling written as a product, which is legitimate because P_256 makes boundedly many queries (completeness-final.md Section 1.1, "Finite spaces").
- **The target is `AbortBound C1Model`** for the concrete model that slice M1 defines. The placeholders are structure fields, not axioms.
- **Quantifier.** For every request. The request is fixed before the answers are drawn, which is the non-adaptive clause of M. Section 8.2 (adaptive requests) is outside both scopes.

### 1.2 S2 statement (not checked: the protocol is not defined)

```lean
theorem FPrime.completeness :
    NonInteractiveArgument.completeness (FPrime.argument C1 P256)
      (init := pure ∅) (impl := FPrime.oracleSpec.randomOracle)
      FPrime.admitted (B ^ 256 + epsPow + epsSamp + epsColl)
```

- `NonInteractiveArgument.completeness` is ArkLib's definition (`ArkLib/NonInteractiveArgument/NARG.lean:66`): for every pair in the relation, the verifier accepts the prover's string with probability at least 1 − error, under a stateful oracle implementation [read].
- `randomOracle` is VCVio's lazy random oracle, a caching `QueryImpl` into `StateT QueryCache ProbComp`. VCVio also has the eager form and their equality (`RandomOracle/Eager.lean`) [read].
- `FPrime.argument`, `FPrime.oracleSpec` and `FPrime.admitted` do not exist.
- **One mismatch to settle.** ArkLib's relation is a fixed set, but an admitted request contains a root commitment that depends on H_setup. The statement must take the polynomial and the point as the input and compute the commitment inside the run.

### 1.3 Where each premise of the paper proof goes

| Premise | S1 | S2 |
|---|---|---|
| **(a) Lean theorems** | V2 Lemmas 4.1, 4.4, 5.4; Lemma 5.3′; Lemma 1.1; Sections 6.1 and 6.4; every row of Section 7; HR Sections 3 and 4; completeness.md Lemmas 6.1 to 6.4, 7.2, 7.3, 7.6, 7.8 to 7.10; the archive results (Hoeffding bounds for ρ_0 and ρ_1, the L2 row bound, the colex law, g_k, the law on I, the encoding charge); Bernstein | all of S1, plus Lemmas 3.1 to 3.9, Theorem 3.10, Lemma 1.2 as a query count, the paper's Lemma 10.7 identities, Lemma 7.3, Theorem 7.4(1), Theorem 5.1(2) |
| **(b) Definitional facts of the Lean model** | V2 Lemma 4.2 and hypotheses (i) to (iii) of Lemma 5.3′ (the product shape); L1 to L17 as the model's layout; the tests, caps and intervals of Section 2.5; Definition A; P_256's control flow; K3's search range; the pool sizes 172, 165, 151 | the same facts become theorems about the protocol definition |
| **(c) Hypotheses about the Rust code** | see the list below | the same list, read as "the Rust code implements the Lean protocol" |
| **(d) Model assumptions** | M: the five oracles are independent random oracles; the request is chosen without access to H_FS, H_dig, H_side, H_off; G4 (one Keccak permutation, random-permutation model, R11); no sponge-collision term for H_FS | the same |

**The trust boundary (c).** Lean cannot see these. Each is a statement that the code at Akita 999b59f0 behaves as the Lean model says.

| Hypothesis | Evidence today |
|---|---|
| L1 to L14: fold kernel, packing map, planes, stage layouts, masks, message order, compositions, terminal encoding | read; 19 real 30-variable transcripts, 1,961 checks, 0 failures (s11) [run] |
| L15 to L17: L0 and L1 carry layout, unfiltered sampler | read; `code_facts.log` part 2; s11 [run] |
| K1: field codec pool rule | read; port equal on 4,234 lengths (s12) [run] |
| K2, K5: one plan entry per field message; no entry before fold 0 | read; C1's plan printed (s12); logged prove and verify of the published row [run] |
| K3: proof-of-work search range and C1's targets | read; s12 [run] |
| K4: attempt order and previews | read; s12, s13 [run] |
| The absorb-site enumeration behind N_d (Lemma 1.2) | read; 79 extracted facts with 145 mutations (s13); one instrumented prove [run] |
| Planner outputs: caps, intervals, widths, 75,163 bytes | planner rerun on the patched and the unpatched revision (s14) [run] |
| The integer operator-norm filter lies between {ρ < R − h·2^-48} and {ρ ≤ R} | archive `tables.py`; the degree-128 table was transcribed, not executed [read] |
| The Rice cost of a terminal response | cited from `l5.md`; one real payload decoded (s11) [run] |
| F′ itself: the offsets, the side digest, P_256's restart | two partial implementations (s01, s02) and the restart on the unedited protocol (s04) [run]. The full edit has never run |

In S1 the last row is the largest gap: the Lean model describes a protocol that no code implements in full.

## 2. Dependency graph

Categories: **E** already in Lean; **D** provable from Mathlib and the existing files in under a day once the model exists; **N** needs a new library piece; **C** needs a certified computation in Lean; **T** trust boundary; **X** blocked.

`Chain` is `swarm/s15-lean-probability/Chain.lean`, `Accept` is `swarm/s16-lean-algebra/Accept.lean`, `Digits` is `lean/OffsetDigits.lean`, `Packed` and `Target` are the two files of this folder.

### 2.1 Skeleton

| # | Statement | Cat. | Where or what |
|---|---|---|---|
| 1 | V2 Cor 4.3, product bound and transfer | E | `Chain.Pr_all_chains_fail_le`, `transfer` |
| 2 | Assembly of ε and ε(0) ≤ 2^-162.05 | E | `Chain.epsilon_bound_256`; `Target.eps_le_rpow` |
| 3 | V2 Lemma 4.1, P_256 follows chain_n | N | the model (M1), then a deterministic simulation argument |
| 4 | V2 Lemma 4.2, independence given 𝒢 | D | holds by the product shape of the model |
| 5 | V2 Lemma 4.4, covering | D | |
| 6 | Lemma 5.3′, ratio form, odd term | E | `Chain.first_admitted`, `first_admitted_ratio_bound`, `first_admitted_no_ratio` |
| 7 | Lemma 1.1, M to M\* | N | skeleton is `Chain.abs_Pr_sub_le_bad`; new: digest chain injective off Coll, birthday bound, fallback probability ρ^8 |
| 8 | Lemma 1.2, N_d | T | a count of code absorb sites. In S2 a query bound (N) |
| 9 | Section 6.1, codec pool bound | D | binomial tail |
| 10 | Section 6.4, search exhaustion ≤ e^-128 | D | `Chain.Pr_exhaust_le_exp`. ArkLib has the same fact for its grinding compiler: `FiatShamir.prEvent_searchNonce_eq_none` [read] |
| 11 | Section 6.3, tensor factor 94/q^4 | D | a union bound in the model |

### 2.2 Tools

| # | Statement | Cat. | Where or what |
|---|---|---|---|
| 12 | Digit laws D1 to D3, energy | E | `Digits` |
| 13 | Freshness, completeness.md 6.1 to 6.4 | D | four lemmas in the product model [guess: not read] |
| 14 | Markov, Cantelli | E | `Chain.markov`, `cantelli` |
| 15 | **Bernstein** (BLM Cor 2.11) | N | not in Mathlib (Section 6) |
| 16 | Hoeffding for signed sums | D | Mathlib `measure_sum_ge_le_of_iIndepFun`, or directly from `Real.cosh_le_exp_half_sq` |
| 17 | Maclaurin's inequality for symmetric means | N | not in Mathlib [read: search]. Used in ρ_2, HR 3.4, 3.5, 4.2 |
| 18 | Gaussian linearization, E e^{γ‖Bε‖²} ≤ Π(1 − 2γσ_j²)^{-1/2} | N | HR Lemma 3.4 step 4. Needs the Gaussian moment of a quadratic form and a diagonalization |
| 19 | Variance of a quadratic form in platykurtic entries | N | V2 Step 5b |
| 20 | A bridge from `Chain.FinProb` to Mathlib measures | N | to use Mathlib's independence and moment lemmas |

### 2.3 Mask laws

| # | Statement | Cat. | Where or what |
|---|---|---|---|
| 21 | Colex law on the first 2^98 ranks: 30 cylinders, π_k, fair signs | N + C small | combinatorial number system; exact rationals |
| 22 | W\* = 54.407603; E z_2² ≤ 105,744.44 | C small | exact rationals, `norm_num` |
| 23 | Isotropy on the outer family O | N | archive `Covariance.lean` has the finite comparison under hypotheses [read: proof.md] |
| 24 | α ≥ 12/25 | C medium + N | checker for the degree-30 Chebyshev dual: positivity by exact dyadic Bernstein subdivision, 31 exact moments |
| 25 | β, the annulus bound | N + C medium | a positive Fourier kernel and an exact grid of cosines at 80 bits (`fourier.py`) [guess: skimmed] |
| 26 | The code's filter is between the two level sets | T | |
| 27 | g_8, g_7, g_5 | C small | binomial tails, `decide` |
| 28 | Accepted masks are independent and uniform on A given pool success | D | |

### 2.4 Rows of B

| # | Row | Cat. | Where or what |
|---|---|---|---|
| 29 | ρ_0 | D + C small | Hoeffding and a union over 5,242,880 coordinates; one exponential enclosure |
| 30 | ρ_1 | D + C small | the same |
| 31 | ρ_2 (completeness.md 7.2) | N + C small | uses 17 and 21 |
| 32 | completeness.md 7.3 | D | uses 22 |
| 33 | HR 3.1, independence at S_3 | N | index arithmetic of layout L7 |
| 34 | HR 3.2, exact row law | N | `Packed.card_tail` covers single units under the shell law [Lean]. Missing: pair units, fixed and excluded positions of a cylinder, weighted field-digit laws |
| 35 | HR 3.3, hazard step | D | |
| 36 | HR 3.4, two top rows, Ψ(h) | N | uses 17, 18 and Hoeffding's lemma (Mathlib `hasSubgaussianMGF_of_mem_Icc`) |
| 37 | HR 3.5, binary row | N | uses 17 |
| 38 | **HR 3.6, π_3 ≤ 0.119194** | **C large** | Section 5.2 |
| 39 | V2 Lemma 5.4, T_4in | N + C small | Steps 5b and 5c are the new mathematics; A_j = 392 is a `decide` |
| 40 | Field-digit laws of a uniform Z_q element, coupling cost | N + C small | |
| 41 | T_4ex: a_4 and the encoding charge ε(E\*_4) | N + C medium | the charge is a seven-fold convolution over the shell (`budget.encoding_bound`), the same technique as 38 at a tiny size [guess: orbit.md not read] |
| 42 | r̄_4 | D | |
| 43 | T_5in, energy | D + C small | Bernstein |
| 44 | **HR 4.1, even positions** | **C medium** | Section 5.2. The full-size instance of `Packed` is this row with single units and uniform digits |
| 45 | HR 4.2, odd positions | N + C medium | K(h) at 53 values of h; the grid argument of `finish.py` |
| 46 | Range-state assembly | E | `Chain.range_state_row` |
| 47 | T_5ex | D | `Chain.exhaustion_row` |
| 48 | T_Tin | D + C small | Bernstein |
| 49 | T_Tex, completeness.md 7.8 and 7.10 | N | the Rice payload bound [guess: not read] |
| 50 | δ | D | |
| 51 | Sum of the rows, B^256 | E | `Chain.rows_sum`, `B_pow_256_le` |

### 2.5 Acceptance (S2 only)

| # | Statement | Cat. | Where or what |
|---|---|---|---|
| 52 | Lemma 3.1, sum-check completeness | E in ArkLib | `sumcheckWith_completeness`, `batchedSumcheck_completeness` [read: names]. Instantiating them for Akita's fused polynomials is N |
| 53 | Lemma 3.2, transcript and offset agreement | X | needs the protocol and a Fiat-Shamir compiler with a side digest; neither exists |
| 54 | Lemma 3.3 | E, D | (a), (b), (c), (e) in `Accept`; (d), (f), (g) are D |
| 55 | Lemma 3.4, rows | E + N | algebra in `Accept`; the honest identities need the protocol |
| 56 | Lemma 3.5 | E + N | algebra in `Accept`; the kernels are in the fork's quotient-free PR and the lift in its mixed-degree PR [read: handoff notes] |
| 57 | Lemma 3.6 | N | the fork's digit range tree |
| 58 | Lemma 3.7 | E + N | algebra in `Accept`; the fork's Euclidean norm PR |
| 59 | Lemma 3.8 | E | `Accept` |
| 60 | Lemma 3.9 | X | needs the protocol |
| 61 | Theorem 3.10 | X | needs the protocol |

### 2.6 Counts

By primary category [argued: my partition].

| Scope | E | D | N | C | T | X | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| S1, leaves 1 to 51 | 7 | 15 | 21 | 6 | 2 | 0 | 51 |
| S2 adds, leaves 52 to 61 | 3 | 0 | 4 | 0 | 0 | 3 | 10 |

The six C leaves are 22, 24, 27, 38, 44 and 25's grid. Two are large (38) or medium-large (44). Twelve other leaves carry a small numeric step.

### 2.7 Which numeric technique for which row

| Row | Technique | Size |
|---|---|---|
| Sum of rows, B^256, ε(0) | `norm_num` on rationals; `Real.exp_one_gt_d9` for e^-128 | done [Lean] |
| ρ_0, ρ_1, T_4in, T_4ex, T_5in energy, T_5ex, T_Tin, T_Tex, δ | closed forms in rationals with a few exp, cosh, log and square-root enclosures: `norm_num`, and Mathlib's `dyadic_interval` with its `exp` extension [read: exists; not tried] | tens of operations each |
| g_k, W\*, A_j, compositions | `decide +kernel` or `norm_num` | small |
| α | a verified checker for the published certificate, run by `decide +kernel` | a degree-30 polynomial, a few hundred subdivision steps [guess] |
| β | a verified checker for the cosine grid | a table of about 128 × 512 entries of 80 bits [guess] |
| π_3, the L5 range state, the encoding charge | exact laws by packed natural-number arithmetic in the kernel (Section 5) | π_3: 9,216 row laws and 3,072 hazard checks |

## 3. Two scopes

| | S1, abstract model | S2, full protocol in ArkLib |
|---|---|---|
| Proves | Theorem 8.1's bound for a Lean model of the F′ fold chain: arrays of digits, masks, offsets as uniform values, the tests and caps, P_256's loops | completeness of a Lean definition of F′ as a non-interactive argument, with Theorem 3.10 for every verifier check |
| New Lean | 14,000 to 22,000 lines, 250 to 350 theorems [guess] | S1 plus 30,000 to 50,000 lines, 600 to 1,000 theorems [guess] |
| Exists today | 1,666 lines in three files (134 theorems and lemmas) and 610 lines here | the same; in ArkLib: sum-check completeness, the grinding compiler, Hachi (16,359 lines, with perfect completeness of its non-recursive opening), the coordinate-wise extraction layer [read] |
| Leaves outside Lean | Theorem 3.10 (acceptance); that the model is F′; the trust boundary of Section 1.3; the random-oracle model | the trust boundary of Section 1.3; the random-oracle model |
| Hardest obstacle | π_3: three hard pieces meet in one row (the exact row law at the scale of 9,216 laws, the top-row lemma with its Gaussian step, the colex law) | there is no Lean definition of the Akita protocol, its design is upstream's (issue #1378, milestones after M0), and P_256's restart with previews is not an honest prover of the form ArkLib's reductions take |
| Achievable | yes | not by this project alone, and not soon |

- **Which answers the author's request.** The request was to make completeness rigorous where the paper uses a heuristic about the witness's distribution across folds. That heuristic is the abort analysis, and S1 is exactly its machine-checked replacement. Acceptance was never heuristic in the paper.
- **Which meets the owner's bar.** Read literally, only S2. S1 can be reported truthfully as: "the abort bound is machine-checked for a stated model; acceptance is a paper proof whose algebra is machine-checked; the model's agreement with the code is measured, not proved". I recommend S1 and asking the owner whether that sentence meets the bar before the work starts.
- **A middle step is cheap.** Add to S1 the acceptance of one abstract fold with an abstract verifier (the rows, the shifted norm check and the fused claim over a commutative ring). Most of it is `Accept.lean`. It does not reach Lemma 3.2 or 3.9.

## 4. Work breakdown

Each slice states its lemmas over abstract finite laws, as `PackedConv.lean` does, so that it does not wait for the model. Slice M1 connects them. Order is by risk. Every slice is checked with `lean-check.sh`, exit 0, no `sorry`, axioms printed.

| # | Slice | Inputs | File | Statement to prove | Days [guess] |
|---|---|---|---|---|---:|
| 1 | π_3 numerics | hr.md 3.2, 3.3, 3.6; `annealed.c`; `PackedConv.lean` | `Pi3Rows.lean` | for the row laws as counts over supports, signs and digits with pair units and cylinder positions: Σ over (e, k) of the hazard bounds, with Ψ and Bin_k as parameters, is at most 0.119194 | 10 to 20 |
| 2 | Top rows | hr.md 3.4, 3.5; `mkparams.py` | `TopRows.lean` | E e^{±hY_top} ≤ Ψ(h) for every legal S_2; the binary-row bound; Maclaurin; the Gaussian step | 10 to 20 |
| 3 | Filter | archive proof.md, annulus.md, `certificate.py`, `fourier.py`, `Covariance.lean` | `Filter.lean` | α ≥ 12/25, the excess bound, isotropy on O, for any A between the two level sets | 10 to 20 |
| 4 | Model (M1, M2) | completeness-final.md Sections 1, 2, 4; completeness-v2.md 3, 4 | `Model.lean` | the definitions of `FoldChainModel` at C1; V2 Lemmas 4.1 and 4.4; the product shape | 8 to 12 |
| 5 | L4 entry | completeness-v2.md Lemma 5.4; `v2.py` | `L4Entry.lean` | Lemma 5.4 with its constants; T_4in ≤ 0.089525291961 | 10 to 15 |
| 6 | Bernstein and the bridge | Section 6 | `Bernstein.lean` | Bernstein for independent variables bounded above, on a finite product space | 3 to 5 |
| 7 | Colex | range.md H1, H2; `budget.colex` | `Colex.lean` | the cylinder decomposition, π_k, Σπ_k = 31, W\*, fair signs | 5 to 8 |
| 8 | L5 range | hr.md 4.1, 4.2; `finish.py` | `L5Range.lean` | even ≤ 0.017913084 and odd(cap_L4) ≤ 0.003845529 | 8 to 12 |
| 9 | Encoding charge | orbit.md; completeness.md 7.6; `budget.encoding_bound` | `Encoding.lean` | ε(E\*_4) ≤ 0.000157056 and monotonicity | 5 to 10 |
| 10 | Early rows | carry/argument.md; completeness.md 7.2, 7.3 | `EarlyRows.lean` | ρ_0, ρ_1, ρ_2 | 4 to 6 |
| 11 | Field digits | `budget.field_stats`; completeness-v2.md Step 4 | `FieldDigits.lean` | the exact digit laws, their moments, the coupling cost | 3 to 5 |
| 12 | Terminal | completeness.md 7.8 to 7.10; completeness-v2.md 7.6, 7.7 | `Terminal.lean` | T_Tin, T_Tex | 4 to 6 |
| 13 | Derivation | completeness-final.md Lemma 1.1 | `Derivation.lean` | the transfer with ε_samp and ε_coll, N_d a hypothesis | 3 to 5 |
| 14 | Small terms | completeness-final.md Section 6 | `SmallTerms.lean` | Pow, Pre, δ | 2 to 3 |
| 15 | Assembly | all | `Theorem81.lean` | `AbortBound C1Model` | 5 to 8 |

Total 90 to 165 worker-days [guess]. Slices 1 to 3 and 5 to 14 are independent of each other. Slice 4 should start at once because slice 15 and the wording of every other slice's hypotheses depend on its types.

## 5. Feasibility test

### 5.1 What was checked

`offset/lean-plan/PackedConv.lean`, 490 lines. Command, from `research/akita-completeness/`:

```
MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/PackedConv.lean
```

Exit 0, about 2 min 10 s, `check.log` [Lean]. No `sorry`, no `axiom`, no `native_decide`. The kernel evaluations depend on `propext` only; the theorems that use them depend on `propext`, `Classical.choice` and `Quot.sound`.

- **The technique.** A weighted finite family is packed as Σ w·β^g. A product of packed numbers is the packed convolution (`pack_mul`, `pack_pi`). When the total weight is below β, division and remainder by powers of β select exponent ranges (`pack_div`, `pack_mod`), the remainder modulo β − 1 is the total weight (`pack_mod_pred`), and digits can be rewritten in a larger base (`repack_pack`). So a tail count of a convolution is a few operations on natural numbers, which the kernel does with its built-in arithmetic.
- **The model.** D positions; a row is hit at exactly W of them (the shell law: a uniform W-subset); each hit carries a uniform balanced base-b digit with a fair sign; R independent rows; one uniform offset. The hit count is carried in the exponent, so the condition "exactly W hits" is a slice of the packed row.
- **`card_tail`** [Lean]: the number of outcomes with exactly W hits in every row and shifted total at least τ equals `tailNum`, a closed natural-number expression, for all parameters.
- **Small instance** [Lean]: D = 16, W = 4, b = 16, R = 3. The coefficient leaves [−72, 63] with probability at most 2.72·10^-5 (`small_outside`).
- **Full-size instance** [Lean]: D = 128, W = 31, b = 64, R = 7, offset window 64, the L5 interval [−2080, 2015]. The coefficient leaves the interval with probability at most 4.27·10^-14 (`full_outside`). The count of good outcomes equals (C(128,31)·128^31)^7·64 (`full_card_good`), which checks the pipeline against a closed form. The packed row has 1,056,896 slots of 898 bits, about 9.5·10^8 bits. The three kernel evaluations take about 110 s of CPU together [run].

### 5.2 What it does and does not show

- **Shown.** Exact convolution laws at the size of one L5 coefficient are within reach of `decide +kernel`, with a soundness proof against a counting statement. The hazard of trusting a C compiler's rounding mode disappears: the arithmetic is exact.
- **Not shown: the real rows.** The instance is not a row of the proof. The real L5 even row has pair units (values a + b, b − a, and 2a or 2b when a pair is hit twice), field digits with their exact non-uniform laws, and the factor (25/12)^7. π_3 also has colex cylinders with fixed and excluded positions and the hazard supremum against Ψ(h) and Bin_k(h). Each is the same technique with a different per-unit factor, and each needs its own soundness lemma (slices 1 and 8).
- **Not shown: π_3's scale.** π_3 needs 128 × 8 × 9 = 9,216 row laws and 1,024 × 3 hazard checks. With exact arithmetic I estimate 30 to 200 CPU-hours in the kernel, split over about a thousand lemmas [guess, extrapolated from the run above]. Two ways to cut it: a rounding layer (slots rounded up to 128 bits, with its own soundness proof, about 400 lines, roughly 50 times less work) or `native_decide`, which adds the axiom `Lean.ofReduceBool` and trusts the Lean compiler.
- **Limits found** [run].
  - The kernel refuses numerals above a size between 10^9 and 4·10^9 bits (`LEAN_NAT_MAX_SIZE`). The first version, with one base, needed 6.6·10^9 bits and was refused. Hence `repack`.
  - Any hypothesis of the form `ω ∈ univ` over a large concrete finite type makes the elaborator and a linter exceed the recursion limit. Concrete instances must go through lemmas stated for general parameters.
  - `omega` fails on goals that contain `10 ^ 16`; `linarith` does not.

## 6. Bernstein's inequality

- **Mathlib does not have it** [read: no declaration or docstring matches "Bernstein's inequality", "Bennett" or "sub-exponential" in the pinned Mathlib; the only "Bernstein" is the polynomial approximation].
- **Mathlib has the parts** [read]: the Chernoff bound `ProbabilityTheory.measure_ge_le_exp_mul_mgf`, the product of moment generating functions `iIndepFun.mgf_sum`, Hoeffding's lemma `hasSubgaussianMGF_of_mem_Icc`, Hoeffding's inequality `measure_sum_ge_le_of_iIndepFun`, and the variance of an independent sum `IndepFun.variance_sum`.
- **What is missing**: the one-variable bound E e^{λ(X − EX)} ≤ exp(λ²σ²/(2(1 − λM/3))) for X − EX ≤ M and 0 ≤ λ < 3/M, and the optimisation in λ. About 250 lines, 3 to 5 days [guess].
- **Where it is used**: V2 Lemma 5.4 Step 2 (through `tail_LF`), T_5in energy and T_Tin. Hoeffding does not replace it: the units are bounded by 2,051 and 6,830 while their standard deviations are far smaller.

## 7. What is most likely to make this fail

1. **Scope.** S1 does not meet a literal reading of "the completeness claim is fully proved in Lean", and S2 depends on a protocol definition that does not exist and that upstream owns. If the bar is S2, the plan does not reach it.
2. **Three analytic leaves that I classified without reading their sources in full**: the top-row lemma with its Gaussian step (HR 3.4), the annulus bound β with its Fourier kernel, and the encoding charge. Each could take weeks, and formalising a paper proof at this level can find an error in it. The slack of 0.18 in B allows a weaker lemma in the first; the second and third have no substitute that I know.
3. **π_3 end to end.** The exact row law at 9,216 laws, with the kernel's size cap and without `native_decide`, is an estimate, not a measurement. If the kernel route fails, the fallback adds an axiom, and the owner must accept it.

## 8. Files

| Path | Content | Check |
|---|---|---|
| `offset/lean-plan/PLAN.md` | this plan | |
| `offset/lean-plan/PackedConv.lean` | the feasibility test, sha256 `3a3596fe…16423` | `check.log`, exit 0 |
| `offset/lean-plan/Target.lean` | the S1 target and ε(0) ≤ 2^-162.05, sha256 `9f436871…8324a` | `check-target.log`, exit 0 |
