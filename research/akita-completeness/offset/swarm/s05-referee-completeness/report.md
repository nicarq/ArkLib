Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

ISSUES

s05-referee-completeness: end-to-end referee of `offset/completeness-final.md`, base commit efbd142fd, Akita 999b59f0, jolt-transcript 25d87ba.

No break of Theorem 3.10 or Theorem 8.1. `report.md` was NOT written: my harness refuses report `.md` files, so this hand-back is the full report. Scripts and logs are in `offset/swarm/s05-referee-completeness/`.

## Possible errors in the note

- **E1. Two printed "≤" exponents are false in the last digit [exact, `rounding.log`].**
  - B^256 = 2^-293.69388, so "B^256 ≤ 2^-293.694" is false (lines 30, 529, 553; also completeness-v2.md line 386). The correct bound is 2^-293.693.
  - N_d²/2^257 = 2^-205.80781, so "ε_coll ≤ 2^-205.808" is false (lines 34, 116, 136, 557). The correct bound is 2^-205.807.
  - ε(0) = 2^-162.050939 is unaffected, because it is computed from exact values.
- **E2. The request clause of model M cannot hold as written [read].** Line 80 says the request, which contains the root commitment, is "independent of the oracles". H_setup is one of the five oracles and gives the commitment key. The proof never uses the false clause: V2 Lemma 4.2 puts the request and H_setup in 𝒢.
- **E3. Section 9 contradicts the verdict on K5 [read].** Line 617 lists "a run of the plan builder" as not established, while line 4 and K5 cite that run. Both are imprecise: the runs are of the published row and the unedited protocol. C1 differs only in the L5 cap, which level 0's plan entries do not read (`plan.rs:109-141`, read by me).
- **E4. Line 204 gives a reason for k ≠ 1 that soundness-final.md 6.4 has withdrawn [read].** The toy mixtures reject the convention-N prover against a different verifier. A matching k = 0 or k = 2 pair accepts.

## Gaps (none changes a conclusion)

- **G1. Premise list incomplete [read].** Line 11 says "the only inputs not proved in this note or its two appendices". Also used:
  - completeness.md Lemmas 6.1 to 6.4, 7.2, 7.3, 7.6, 7.8 to 7.10;
  - soundness.md 1.3, soundness-fprime.md 0 and 1.1, soundness-final.md P4;
  - Lemma 1.2's absorb-site enumeration, which is a code reading outside K and L;
  - the plan-row fields of Section 2.5 beyond caps, bytes and bits;
  - the paper's statement that accepted fold challenges are units (Section 8.2, used in Lemma 3.9(c)).
- **G2. Theorem 3.10's list of verifier checks has no source**, yet line 49 says "No step of this note is argued". Lemma 10.7's list also names a setup-product check. It is vacuous at C1 but has no row.
- **G3. V2 Lemma 4.2 was written for three oracles [argued].** H_o is not prefix-keyed, so all of it is 𝒢-measurable, like H_setup. M\*'s fallback table is prefix-keyed and splits into the D_n. The lemma holds, and the note should say so.
- **G4. Lemma 1.2's "an unaccepted proof-of-work candidate makes no H_dig evaluation" does not follow from E0 and K3 as written.** The supporting fact is that jolt absorbs candidates into a sponge-only clone (`prover.rs:136-143`, read), which the lemma does not cite. Even if every candidate were digested, ε(0) = 2^-162.050512 at N_d = 2^41.614 and 2^-162.050187 at 2^42.022, both below 2^-162.05 [exact, `pow_digest.log`].
- **G5. Lemma 5.3′ wording.** 𝒜_h should be the σ-algebra of the query and answer transcript up to a stopping time. A′_h should include (A1), since o^(h) is keyed after the accepted counter.
- **G6. P_256 pseudo-code** puts the tensor and pool line after the stage loop, but those events occur inside a stage. The proofs hold under either reading.
- **G7. K1's clause "at most 64 elements" is used by no step.**

## What I verified

- **Chain from per-stage bounds to B.**
  - V2 Lemma 4.1 holds with this note's P_256, and Lemma 4.4's eleven events cover every failure path.
  - The 256 chains are independent given 𝒢 in M\*.
  - hr.md Lemma 3.1's conditioning is correct: legality is kept only for the two top elements of a column, so the low digits stay unbiased [read].
  - The uses in V2 7.2 to 7.7 follow, and I recomputed r̄_4, T_5in, T_5ex and T_Tin by hand from V2's constants.
- **Lemma 5.3′.** Hypotheses (i) to (iii) hold at the E1 keys. The identity and the ratio form are exact on 200 random toy laws. My negative control (Φ redrawn per attempt and read by admission) exceeds the right side in 68 of 200 [run, `check.log`].
- **Lemma 1.1.** The injectivity induction, identical-until-Coll, D = 91,652,480 and the per-draw total variation 2^-202.9651 are correct [exact].
- **Lemma 1.2.** N_d = 50,721,536 [exact], with G4.
- **Theorem 3.10, every row.**
  - Lemmas 3.1 to 3.9 hold.
  - All thirteen rows of Lemma 3.4 match soundness-final E3 and the E1 site table, and the site lengths match rank × blocks × d of the plan rows.
  - The sign algebra of Lemma 3.5(b), the carry intervals, |z| bounds and R7 bound of Lemma 3.3, the shifted norm steps, and Σ m_bind·w = C_bind are correct.
- **Section 6.** The codec bound, the absence of a pre-root tensor event (paper Figure 4 step 0 and Section 8.2), and the search count 6,419,200 are correct. The logged run shows 505 = 498 + 7 searches and 498 field messages per transcript [read].
- **Theorem 8.1 arithmetic [exact].**
  - The twelve rows sum to 0.451487605665.
  - ε(0) = 2^-162.050939 < 2^-162.05.
  - ε(2^32 − 1) < 2^-129 with margin 0.5173·2^-161, and ε(2^32) > 2^-129.
  - The N_d thresholds are 2^42.182 and 2^47.525.
- **Premises.** Every one of M, K1 to K5, L1 to L17 and C is used as stated, apart from G7.

## Exact text changes

1. Lines 30, 529, 553: `2^-293.694` becomes `2^-293.693`.
2. Lines 34, 116, 136, 557: `2^-205.808` becomes `2^-205.807`.
3. Line 80, last sentence: "The polynomial, the point and any prover coins are chosen independently of H_FS, H_o, H_dig and H_off. The root commitment and the claimed value are computed from them and from the setup that H_setup gives, so the request may depend on H_setup." Lines 12 and 535: "chosen without access to H_FS, H_o, H_dig or H_off".
4. Line 617: "A printed plan for C1 itself. The plan that was built and printed, and the logged prove and verify, are for the published row and the unedited protocol. C1 differs only in the L5 cap, which level 0's plan entries do not read (`plan.rs:109-141`)." Line 4: add "of the published row" after "prove and verify".
5. Line 204, replace the last-but-one sentence: "These mixtures reject the convention-N prover. A prover and verifier that agree on k = 0 or k = 2 accept, so completeness gives no reason to prefer k = 1. R7 fixes k = 1 because the quoted soundness theorems need hypothesis C1 as written (soundness-final 6.4)."
6. Line 11: name completeness.md, soundness.md 1.3, soundness-fprime.md 0 and 1.1 and soundness-final.md P4 beside the two appendices. Add the G1 items to Theorem 8.1's premise list.
7. Line 49: "No probability or algebra step of this note is argued. The list of verifier checks in Theorem 3.10 is read from the paper's Figures 4 and 5, Section 8.2 and the list in the proof of Lemma 10.7."
8. Theorem 3.10 table, new row: "setup-product check | none at C1 | the schedule has no offloaded edge".
9. Section 2.4: move the tensor and pool line inside the stage loop, as "at any point of the phase".
10. Section 5: define 𝒜_h by the transcript up to the stopping time. In the ratio form write "the proof-of-work search, the pool and the cap".
11. Theorem 8.1 proof, second bullet: add the H_o and fallback-table sentence of G3.
12. Lemma 1.2, first paragraph: cite jolt-transcript `src/prover.rs:136-143` for the sponge-only candidate clone.
13. Lemma 3.8, last sentence: "The same parts hold, without C_bind."
14. Optional: drop the 64-element clause from K1.

## Verdict

- **Theorem 3.10: I would sign it as stated.** It is a theorem about the written specification, relative to the honest identities of the paper's Lemma 10.7 and to K and L. Changes 5, 8 and 9 are wording. It says nothing about running code: F′ and P_256 are not implemented, and the toy runs one fold.
- **Theorem 8.1: I would sign it after changes 1, 2 and 3.** Changes 1 and 2 fix two inequalities in the theorem's own table that are false in the third decimal. Change 3 replaces a model clause no request can satisfy. Changes 6 and 11 complete the premises. The conclusion ε(0) < 2^-162.05 is unaffected, relative to M with the G4 assumption, L, K, C and the cited bounds of V2, HR and completeness.md.

## Not checked

- The numeric constants of V2 and HR (π_3, T_4in, even and odd, g_k, the encoding charge, ρ_2's row bound). I recomputed only the assembly.
- K5 by a run, and L1 to L17 and K1 to K4 line by line in code.
- The Lean file, the planner, `fixes-final/code_facts.py`, and `accept_toy.py` line by line.
- soundness-final.md beyond Sections 0 to 2, P3, P4 and 6.
- The cited archive notes beyond `carry/argument.md` lines 25 to 55.

## Commands (from `offset/`, all exit 0)

- `git rev-parse HEAD` gives efbd142fd0e1d991f76f8fce50b5bd5d435d26c8.
- `python3 -I final.py` and `python3 -I accept_toy.py`, run in `completeness-final/` with output redirected to my folder: both byte-identical to the stored logs (`diff -q` exit 0).
- `python3 -I check.py > check.log` in my folder: 24 PASS, 0 FAIL.
- Two inline decimal scripts wrote `rounding.log` and `pow_digest.log`.
- `git -C /tmp/akita-w2/akita show HEAD:crates/akita-params/src/transcript_grinding/plan.rs`, read lines 95 to 145.
- `git status --short` in the research worktree: only `swarm/` is untracked. No existing file was edited.

Files are in `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/swarm/s05-referee-completeness/`:
- check.py
- check.log
- rounding.log
- pow_digest.log
- final.rerun.log
- accept_toy.rerun.log
