# Changes for referee-final.md

This list has one entry for each finding of [referee-final.md](../referee-final.md). It names the files and lines that changed, the evidence label and what is still open. Line numbers refer to the files as they stand after this revision. `CF` is `offset/completeness-final.md` and `SF` is `offset/soundness-final.md`.

Labels: [run] means a script in this tree executed it with exit 0. [read] means it was read in the pristine sources or the paper. [argued] means a written argument with no script.

The `manifest.sha256` entries for the edited files are now stale. The brief directed these edits and did not ask for the manifest to change, so it was not changed.

## Findings to read first

- **M_0 = 0 at C1.** The plan builder has no entry before FoldResponse at level 0 (`plan.rs:104, 131-135, 203, 214`; validation `schedule.rs:22-24, 662-667, 757-761`). The earlier headline 2^-129 came from the u32 plan limit. The earlier notes' M_0 ≤ 2^20 was never established. [read; `code_facts.log` part 3]
- **The earlier domain list was incomplete.** The hand-typed list in `final_checks.py` had 8 names. The sources contain 17, and the missing 9 include `schedule-row/v3`, `akita-l2-route-v1`, the setup-claim batch, jolt's v2 SHA3 and Keccak domains, spongefish's `irtf` session id and three `sis-estimator` names. None is prefix-comparable with the edit's tags. [run; `final_checks.log` part 1]
- **The earlier toy had the misplaced γ.** `accept_toy.py` implemented the W2 display error in 3 places. It accepted anyway, because that part sums to 0 on honest inputs. It is now corrected, and the log did not change. [run]
- **Neither the paper nor the code records (λ_FS, Q_max) for fp32,** although the paper requires it of every schedule (line 1885). This agrees with referee-final Section 3. [read]

## W1. The reason given for excluding k = 0 and k = 2 was false

Status: **fixed.**
- **SF 614-633 (Section 6.4).** The table verdicts for k = 2 and k = 0 now read "excluded". A new paragraph, "What is wrong with k ≠ 1", gives four points.
  - The literal hypothesis C1 fails, so the quoted theorems cannot be cited word for word.
  - It is not a soundness attack, because sibling differences cancel k·o and the radius 64·13²·S_max is the same for every k.
  - The earlier radius comparison is withdrawn.
  - The honest prover is rejected.
  It also names the consequence for R7.
- **SF 782 (N4).** Rewritten to match.
- **SF 794 (Section 11).** States the corrected reason.
- **`soundness-final/final_checks.py`.**
  - Part 2, lines 329-330 and 351-383: the convention labels are corrected. New checks cover the k-independent sibling difference (rows' difference = certified difference, ≤ 4 S_max, for k = 0, 1, 2) and the honest convention-N prover rejected by the k = 2 and k = 0 verifiers (6 of 6 each).
  - Part 3, lines 416-417: the false PASS is replaced by a printed single-response bound and a check that the radius is at most the key.

Evidence: [run] `final_checks.log` parts 2 and 3 (69 PASS).

Open: no soundness proof for k ≠ 1 is attempted. SF 633 says so.

## W2. γ misplaced in (125′) and Lemma 3.8

Status: **fixed.**
- **CF 195.** Now reads (γ eq̃ + ζ_bin eq̃_Ibin) w̃(w̃ + 1).
- **CF 372 (Lemma 3.8, fourth bullet).** Now ζ_bin·Σ.
- **CF 66.** A row in the Section 0 table.
- **`completeness-final/accept_toy.py` 461, 465, 627.** The same correction.

Evidence: [read] `stage2.rs:309-310, 334-342, 374-377, 488-491`, checked in `code_facts.log` part 4. [run] `accept_toy.py` exit 0, and its log is byte-identical to the previous one.

Open: none.

## W3. Stale or imprecise references

Status: **fixed.**
- **SF 78 (E0).** Now cites `FoldPreview::new` at `proof_stream.rs:960-975`, with the copy at 967, in place of 990-1000.
- **SF 531 (Section 5.3).** Now cites completeness-final Theorem 8.1 and Lemma 1.2 in place of completeness-v2 and 2^-121.4454. The §11 references in SF now point to completeness-final.
- **CF 94 (K4).** Rewritten in five steps.
  1. The preview absorbs the nonce (969).
  2. `grind` fingerprints after that absorb (991).
  3. The live channel sends the same nonce first (`replay.rs:378`).
  4. `commit` compares the fingerprints, makes one empty absorb (945-949) and installs the sponge (935-951).
  5. It is called at `replay.rs:393-399`.

Evidence: [read] each line is checked by `code_facts.log` part 5.

Open: none.

## G1. N_d had no derivation

Status: **fixed, with one model input stated as such.**
- **CF 132-147 (Section 1.5).** The new Lemma 1.2 proves N_d ≤ 256·75,246 + 5·6,291,712 = 50,721,536 < 2^25.6, so ε_coll ≤ 2^-205.807. The proof has 7 steps.
  1. Channel creation: 3.
  2. Prover-message absorbs: at most proof_bound_bytes = 75,163, because each writes at least 1 byte.
  3. Commit's empty absorbs: 7.
  4. Public absorbs: 73. Every absorb call site in the non-test Akita sources is enumerated and classified, and the check fails if one is missing or unclassified.
  5. Previews: 5 per attempt.
  6. The sum.
  7. Sensitivity.
- **CF 16, 34, 108 and 116.** The count is updated.
- **CF 557 and 571 (Theorem 8.1).** The table row and the remark are updated.
- **SF 531.** The count is updated there too.
- **`fixes-final/code_facts.py` part 1.** It computes the count.
- **`completeness-final/final.py`.** It imports the count, and part F checks it.

Evidence: [read] each absorb site, checked in `code_facts.log` part 1. [run] the exact integer count.

Open: 75,163 is the planner's proof-byte model, and the code's proof-size test (`proof_size.rs`) was not run. Theorem 8.1 tolerates a per-transcript count up to 2^34.18, which is 2^17.9 times the count. CF 140, 145 and 608 state this.

## G2. ρ_0, ρ_1 and the L2 row bound used L0 and L1 inputs that were not premises

Status: **stated as open premises, with code locations, and the arithmetic recomputed from them.**
- **CF 445-447.** New premises:
  - L15, the L0 carry layout: 1,024 blocks, 512 positions, base 2^7 with 5 digits, masks ±1:31 and ±2:10, A_width 2,560, d_A 2,048;
  - L16, the L1 carry layout: 110 blocks, base 2^3 with 1 digit, masks ±1:31;
  - L17, fair independent signs from the unrestricted challenge family.
  Each premise cites file:line.
- **CF 101 (Section 1.3).** Cites the recomputation.
- **CF 14.** "Seventeen facts".
- **CF 585 and 607.** Section 9 lists the new premises and the recomputation.
- **`fixes-final/code_facts.py` part 2.** It parses the plan rows and recomputes ρ_0 ≤ 3.279282523·10^-3 and ρ_1 ≤ 1.478524806·10^-9, both below the cited values.

Evidence: [read] every citation, checked in `code_facts.log` part 2. [run] the two values.

Open:
- L15 to L17 are code readings, not proofs.
- No L0 or L1 dump was examined.
- The Hoeffding argument itself stays cited from `carry/argument.md`.
- The L2 row bound still rests on L1, L2 and L11 as before.

## G3. Cited constants that no referee has rerun

Status: **could not do in this round. It was outside the brief and remains open.**
- The only new work here is the ρ_0 and ρ_1 arithmetic of G2.
- CF Section 9 ("Implementation status", last bullet, and "Assumed") still lists the constants of Section 1.3 as used as stated.
- None of π_3, the odd K(h) table, ε(E*_4), ρ_2, the g_k numerics, the Rice cost, 498, 94, E_plan, the coefficient-route SIS bits or ε_int term by term was rerun.

## G4. Model assumptions: three Keccak-based oracles

Status: **stated as an explicit open assumption, and the domain strings are now extracted from the code.**
- **CF 13 and 535.** Assumption lines in the premises and in Theorem 8.1's model. SF 55 (Model, G4) and SF 236 (Theorem F setting) say the same.
  - Independence of H_FS, H_dig and H_off rests on domain separation only.
  - No indifferentiability or joint domain-separation statement is proved.
  - No sponge-collision term is carried, as in the paper.
  - Completeness holds only for requests chosen without oracle access.
- **SF 88 and CF 606.** T_DIG, T_OFF and the v9 renamings belong to the unimplemented edit and do not occur in the code.
- **`soundness-final/final_checks.py` part 1, lines 47-100.** `code_domains()` extracts 17 names from the Akita, jolt-transcript and spongefish sources (skipping tests, benches, examples and comments). It checks that the edit's tags are absent and are not prefix-comparable with any extracted name, in raw or zero-padded form.

Evidence: [run] `final_checks.log` part 1.

Open: the assumption itself. No proof is attempted.

## G5. Provenance of the planner figures and implementation status

Status: **fixed.**
- **CF 105 (Section 1.3, "Planner provenance").**
  - It names revision 999b59f0 plus `pricing/planner-probe.patch` (7 files, +217 −16).
  - It summarizes the whole patch, which I read: the probe, the `w2` switchboard, the read-only accessors and the flag-gated branches. The live cap multiplier is neutral at 1.0.
  - It reports the reruns. Factor 1.0 equals the committed artifact's schedule rows. C1 equals the archived TSV and differs from the published schedule only in the L5 cap.
- **CF 27 and 543.** The configuration lines.
- **SF 25 and 43.** The Sources lines.
- **Implementation status blocks.**
  - CF 7 (verdict) and CF 39.
  - CF 610-614.
  - SF 44 and SF 235.
  - The Section 11 block of SF.
  - All say F′ and P_256 are not implemented, that the code supports the unedited protocol, and that the toy covers one fold only.
- **`fixes-final/planner-rerun/`.** The three reruns, each with exit 0.
- **`code_facts.py` part 6.** The patch statistics and the TSV comparisons.

Evidence: [read] the patch. [run] the reruns and `code_facts.log` part 6.

Open: soundness still rests on about 35 quoted paper results, as before. SF Section 11 lists them.

## Headline caveat: 2^-129 is the u32 plan limit times 2^-161

Status: **fixed. The bound is now stated as a function of M_0, and a smaller M_0 was read from code.**
- **CF 3-5 (verdict), 29-37 (Numbers), 95 (K5), 495-499 (Section 6.2) and 545-572 (Theorem 8.1).** ε(M_0) = B^256 + ε_pow + M_0·2^-161 + ε_samp + ε_coll.
  - K5 gives M_0 = 0 at C1, so the bound is ε(0) = 2^-162.0509 < 2^-162.05.
  - From K2 alone, ε(2^32 − 1) < 2^-129 with margin 0.517·2^-161, and ε(2^32) > 2^-129.
- **`completeness-final/final.py` part G.** It checks these values in 80-digit decimal. It also checks the N_d tolerances (2^42.18 and 2^47.52) and the superseded figure for M_0 ≤ 2^20 (2^-140.999).

Evidence: [read] K5, checked in `code_facts.log` part 3. [run] the values in `final.log` part G.

Open: K5 is a reading of `plan.rs`. No plan-builder run printed C1's plan (CF 617).

## Section 3 of the report: effective bits against the paper's 128

Status: **fixed.**
- **SF 696-703 (new Section 7.5).**
  - The paper's 128 is per hash query with proof of work priced in: Table 14 (line 10867), (146) (line 4349) and `TRANSCRIPT_SECURITY_BITS = 128` (`transcript_grinding.rs:16`, `challenge_order.rs:94-95`).
  - The table of 7.2 is an advantage bound at a fixed budget with no proof-of-work credit (lines 4201, 4395 and 9718).
  - The per-query figures are 114.31 to 114.55 and 115.81 to 116.00.
  - 4095/|E| = 2^-116.000, which becomes 2^-128.000 with 12 work bits.
  - The edit costs 0 bits on either scale.
  - No (λ_FS, Q_max) pair is recorded for fp32 (line 1885).
- **`final_checks.py` part 4, lines 485-515.** The new checks.

Evidence: [read] the paper and code lines. [run] part 4.

Open: a 128-bit level under (195) is not established for either protocol (SF Section 7.4), as before.

## Reruns

Each script was run with `python3 -I`, and its log was regenerated.

| Script | Exit |
|---|---|
| `fixes-final/code_facts.py` | 0 |
| `completeness-final/final.py` | 0 |
| `completeness-final/accept_toy.py` | 0 |
| `soundness-final/final_checks.py` | 0 |

No referee has read this revision. CF 602 says so.
