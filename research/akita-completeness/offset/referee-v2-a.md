# Referee report A on completeness-v2.md

24 December 2026. Independent referee. I did not write the note. I looked for an error that breaks Theorem 7.9 and did not find one.

**Judgment.** Theorem 7.9 as stated is an abort bound. It follows from the premises listed in the verdict line. Yes.

**Counts.** Nine requested items. Six VERIFIED outright (2, 3, 4, 5, 6, 9). Two VERIFIED with a WRONG sub-finding (1 and 7). Item 8 produced two WRONG findings on scope and wording, and a list of under-declared premises. Four WRONG findings in total. None breaks the theorem. One changes a printed constant in the tenth digit. A NOT CHECKED list is at the end.

Evidence labels. **[measured]** means I ran it and the log is under `referee-v2-a/`. **[inferred]** means I derived it by reading. **[guess]** means neither.

## 1. Findings, by severity

### W1. The headline says completeness, the theorem bounds abort only. Scope, not a broken step.

- **Line.** Line 3, "**Verdict: PROVED.**", under the title "Completeness of the offset prover". Theorem 7.9 (line 335) bounds Pr[P_256 aborts].
- **Defect.** Completeness needs the verifier to accept every completed run. Line 468 lists that as not proved, "argued from the row equations". It is not among the four premises of the verdict line. [inferred]
- **Effect.** The abort bound stands. The completeness claim rests on one more premise than the verdict line names.
- **Corrected statement.** Either "Verdict: abort bound PROVED", or add acceptance of completed F' runs to the premise list.

### W2. "No probabilistic hypothesis remains" is false as worded. Wording only.

- **Line.** Line 3, against line 6.
- **Defect.** H_F is an assumed probability bound, 2^-161 per message on at most 2^20 messages. The decoder is not archived (line 456). `ledger.md` line 156 says "message count not established" and marks the row conditional. [measured, by reading both files]
- **Effect.** H_F is listed, so the theorem is not affected. It enters ε_F = 2^-141 and δ only. The total is dominated by ε_Z = 2^-121.445, so H_F could be weaker by a factor 2^19 before the fourth decimal of the exponent moved. [inferred]
- **Corrected statement.** "No probabilistic hypothesis on the prover's stage inputs remains. H_F is an assumed probability bound."

### W3. Lemma 5.3 is stated conditionally on the cells that its uses average over. Proof gap, repairable with no constant change.

- **Lines.** Line 171 fixes "S_h and the field cells of S_{h+1}" in 𝒜. Line 175 defines E_1 as the law of one attempt given 𝒜. Line 186 then uses sup E_1[f | A'_h, S_h, masks]. Lines 304 to 310, 312 and 321 to 324 bound that sup by tail_5, even and tail_T. Those three constants are averages over the field cells of S_{h+1}.
- **Smallest counterexample to the literal reading.** K = 1. One cell c uniform on {0,1}, fixed in 𝒜. Every attempt admitted. f = 1{c = 1}. Given c = 1 the left side is 1. The averaged bound is 1/2.
- **Why the theorem survives.** Three facts close it. p and Pr_1[A'_h] do not read the next witness's field cells. Those cells are drawn before the attempts (item 3). They are independent of S_h. Taking the expectation over the cells after the conditional identity gives line 186 with the averaged sup. [inferred]
- **Check.** `toy_first_admitted.py` enumerates this exactly. The identity and the ratio bound hold in every case and in 200 random instances. The form averaged over a cell fixed before the attempts also holds (0.380396 ≤ 0.615385). A negative control, with the cell redrawn per attempt and read by admission, gives a selected probability 0.4133 against 1/3. So the "drawn before, not read" condition is load-bearing. [measured, `toy_first_admitted.log`]
- **Corrected statement.** Add one line after 186. "Here E_1 also averages over the field cells of S_{h+1}. This is valid because p and A'_h do not depend on them."

### W4. Section 8 table does not sum to the printed B. Constant only.

- **Lines.** Line 368 says "rounded up on a 10^-12 grid". The table prints nine digits. Line 384 and line 335 print B ≤ 0.451487606.
- **Corrected value.** The printed rows sum to 0.4514876065, which is above 0.451487606. The twelve-digit terms in `v2.log` sum to 0.451487605665, which is below it. So the script's B is right and the table is rounded on a coarser grid than it says. [measured, `independent.log`]
- **Effect.** None on the headline. B ≤ 0.451488 holds either way. Any B ≤ 0.707107 gives B^256 ≤ 2^-128, far below ε_Z.

## 2. The nine items

### Item 1. Chain independence, transfer, first-admitted ratio. VERIFIED, with W3.

- **Independence.** R_n is a function of 𝒢 and the oracle on D_n. The D_n are disjoint because the L0 nonce is in every absorbed prefix. B is claimed for every 𝒢-history, so the product bound B^256 follows. [inferred]
- **Transfer.** P_256 and chain_n try the same nonces in the same order with the same admission rule. At L1 to L3 the chain's single attempt is P's first. If chain_n completes, P_256 outputs. So an abort implies every R_n, or Pow, or Pre. [inferred]
- **Probability space of Lemma 5.3.** Given S_h, the attempts are i.i.d. because each absorbs its nonce first. The identity E[f(ω_k*)1{exists}] = E_1[f·1_adm](1 − (1 − p)^K)/p is exact. [measured on the toy, exact rationals]
- **r̄_4.** (a_4 + 1 − g_8)/(a_4 − ε) is decreasing in x, and x ≥ a_4 on the good set. Admission does not require G_4 (completeness.md line 545), and the bound Pr_1[A'_4] ≤ x + 1 − g_8 accounts for that. My value is 1.39764273 from rounded-up cited inputs. The note prints 1.397642700. Both are below 1.398. [measured, `independent.log`]

### Item 2. L4 input-energy concentration. VERIFIED.

- **Packing against the code.** I ported `pack_tensor_base_lift_i8_digits` from `crates/akita-types/src/field_reduction.rs` lines 300 to 460 myself. Singles land at [0,16) and [64,80). Pairs are (a + b, b − a) at distances 32, 64, 96. P·Pᵀ is diagonal. [measured]
- **392.** A_j = Σ_k w_k ω_(k−j) = 392 for all 128 shifts. [measured]
- **Exact mean.** E‖c·Pack(ξ)‖²_w/σ² = 31·392 = 12,152 for 43 masks, random and structured. D = 31·392·(85/4)·4688 = 1,210,582,240. The mean does not depend on the mask law. [measured]
- **Layout counts.** m_e ∈ {9, 10}, Σ m_e = 4,688, Σ m_e² = 42,992, max |N(e)| = 5. [measured from the cell-index rules]
- **Variance.** Var(Ξ) ≤ 55,040,982,752,412. E(ΣT_e)² ≤ 162,879,832,728,993. V_X ≤ 1,085,296,444,798,274. All from my own colex law and my own field-digit moment recursion, which I checked by brute force on five small cases. All match `v2.log`. [measured]
- **Cantelli.** It needs only a variance bound and a mean bound that hold for the conditional law. Both are proved for every 𝒢-history and every legal S_2. Q ≥ 0 makes Markov on Q valid. [inferred]
- **Total.** T_4in = 0.089525291960 with parts 0.000973642, 0.001908489, 0.002285443, 0.015682025, 0.068675693. Matches. [measured]

### Item 3. Next witness's field cells are drawn before the attempts. VERIFIED.

- soundness.md Section 1.2 keys T_4 through fold 3's proof-of-work nonce and E_4 before fold 4's challenge. soundness-fprime.md does not move them. [measured, by reading]
- The code sends the opening payload before the fold grind (`crates/akita-prover/src/protocol/ring_relation.rs` lines 225 to 345, then `fold_grind::sample_multi_group_fold_decompose_witnesses`). [measured, by reading at 999b59f0]
- The L4 admission tests read S_4, the masks and u^(4). They do not read the field cells of S_5. [inferred]
- The T_5 cells of S_T are keyed by the kept L4 attempt's nonce. Their tag is distinct, so they are fresh answers and independent of the L5 selection. [inferred]

### Item 4. L5 range term as Markov over the S_5 state. VERIFIED.

- π_5 ≤ π^even + π^odd is a union bound. Even goes through the ratio, r̄_4·even. Odd uses a sup over the top cells and averages only over odd field rows, which selection does not touch. Markov then gives (r̄_4·even + odd)/θ_5. [inferred]
- Arithmetic. (1.397642700·0.017913084 + 0.003845529)/0.126110 = 0.229019. [measured]
- **Even constant, independently.** My exact convolution gives 1.283716·10^-8 per coefficient against 1.283717·10^-8 in `hr/l5.log`. Even = 0.017913082 against 0.017913084. [measured, `even_check.log`]
- **Odd constant.** Not recomputed. A Gaussian estimate of the worst case is near 8.9·10^-4, below the proved 3.85·10^-3. [guess]

### Item 5. Exhaustion terms at L4, L5 and T. VERIFIED.

- **L4.** p ≥ a_4 − ε(E*_4) = 0.018644655 on {E(S_4) ≤ E*_4}. T_4ex = exp(−4096·p) = 6.8·10^-34. [measured]
- **L5.** p ≥ g_7(1 − 31E*_5/cap_L5) − θ_5 = 0.001885951 on 𝒮_5. T_5ex = 0.000441712. The range charge is the state bound θ_5, and the filter charge is g_7. [measured]
- **T.** p ≥ g_5(1 − 31x_T/cap_T) = 0.0143. T_Tex = 3.9·10^-26. [measured]
- Each bound holds for every input in its good set, because Markov with the (31/128)·Id identity needs only E(S_h) and the law on I. [inferred]

### Item 6. Configuration at 73,231 bytes. VERIFIED.

- `diff` of `planner/L4x1_L5x1_Tx1.tsv` against `planner/L4x1_L5x1.1_Tx1.tsv` changes one field, the L5 cap, 1,457,283,367 to 1,603,011,704. Bytes stay 73,231. collision_l2sq stays 2^44.000. SIS bits stay 169.070 four times, 173.840, 195.835, 195.835. [measured]
- 64·169·cap_L5 = 2^43.979 < 2^44, so the key does not move. [measured]
- The ×1.1 is needed. At the published cap, g_7(1 − 31E*_5/cap_L5) is about 0.041, below θ_5. [measured]
- Soundness at the new cap rests on the planner's bits only. The note says so on line 467.

### Item 7. B, B^256 and the total. VERIFIED, with W4.

- Rerun of `v2.py` is byte-identical to `v2.log`. [measured, `v2.rerun.log`]
- My exact-rational script gives B ≤ 0.451487613. It is 7·10^-9 above the note only because I rounded the cited ε, even and odd upward. [measured]
- log2 B^256 = −293.694. Smallest N with B^N ≤ 2^-128 is 112. Total 2^-121.445409 < 2^-121.4454. [measured]

### Item 8. Hidden hypotheses and premise L. See W1 and W2.

- **Is L probabilistic in disguise?** No. It is a deterministic statement about where cells sit and what they weigh. [inferred]
- **How L was checked.** By code reading, plus one dump (`dump_dense_s0`). The dump matches the pack map on 5,904, 1,972, 896 and 634 cells. It prints the S_3 cell-kind pattern for cells 0 to 59 only. The fold-row formula was not dump-checked. I confirmed it by reading `decompose_fold_partitioned.rs`. [measured for the pack map and the fold kernel, by my own port and reading]
- **Used but not in the verdict line's description of L.** [inferred]
  - The S_4 and S_T row layouts, used by the cited ε and by Lemma T.
  - The field decomposition window (`budget.field_range`).
  - Independence of the row masks within an attempt.
  - The mask laws, cited from range.md H1 and H2.
- None of these is a probability assumption about a witness. Each is a code or model fact. They should be named.

### Item 9. No proved upper bound is below a measured rate. VERIFIED.

- 64 rows, 58 distinct nonzero transcripts. [measured]
- L3 range, worst run 325/4,096 = 0.0793 < 0.119194.
- L5 range, worst run 3/4,096 = 7.3·10^-4 < 0.0218. L4 range 0. Cap rejections 0.
- Two transcripts have an admitted attempt above E*_5 (45,114,100 and 45,051,650). That is consistent with a 1.05·10^-3 probability bound.
- The runs are of the un-offset prover, so they cannot confirm a bound. They can only contradict one, and none does.

## 3. NOT CHECKED

- The π_3 computation in `annealed.c`, and the K(h) table behind the odd bound.
- The value of ε(E*_4), beyond reading `budget.encoding_bound`.
- The ρ_2 script and the `carry/argument.md` rows behind ρ_0 and ρ_1, beyond matching the cited numbers.
- H_F and its message count.
- Soundness of F' and of the L5 ×1.1 cap.
- The Lean file. The theorem names exist and I found no `sorry` or `axiom`. I did not rebuild it.
- The Rice cost formula of Lemma 7.8.
- Acceptance of completed runs (W1).

## 4. Files

All under `offset/referee-v2-a/`. I changed nothing else.

- `toy_first_admitted.py`, `toy_first_admitted.log`. Lemma 5.3 on an exactly enumerated toy.
- `independent.py`, `independent.log`. Packing port, layout counts, Lemma 5.4 constants, stage constants, B, B^256, total.
- `even_check.c`, `even_check.log`. Even-position shell probability by exact convolution.
- `v2.rerun.log`, `v2.rerun.err`. Rerun of the author's script.
