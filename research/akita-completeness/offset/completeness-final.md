# Completeness of the offset prover at the fp32 direct schedule, final version

**Verdict: PROVED under the listed premises, for requests chosen without access to H_FS, H_dig, H_side or H_off.** For every such admitted request, the honest prover P_256 of the edited scheme F′ at configuration C1 outputs a proof except with probability ε(M_0) := B^256 + ε_pow + M_0·2^-161 + ε_samp + ε_coll, and the verifier of F′ accepts every proof that P_256 outputs (Theorem 8.1). Here M_0 is the number of field challenge messages drawn before the root loop.
- **At C1, M_0 = 0** (premise K5, read from the plan builder; confirmed by building and printing C1's own plan, `swarm/s12-codec-plan/plan_C1.log`, and by a logged 30-variable prove and verify of the published row, `referee-fixes.md` check 1 [run]), so the completeness error is below 2^-162.05. The figures, with certified arithmetic, are ε(0) ≤ 2^-162.050187 when the side digest is evaluated on every proof-of-work search copy (N_d < 2^42.022), and ε(0) ≤ 2^-162.050939 for an implementation that skips the digest on search copies (N_d ≤ 50,721,536) (Lemma 1.2; `completeness-final/final.log` part G, exact rational arithmetic, exponents rounded up).
- **Without K5**, the only count available is the u32 plan limit M_0 ≤ 2^32 − 1 (K2). Then the error is below 2^-129, but only with margin 0.517·2^-161. That figure is the plan limit times 2^-161, not a property of the schedule, and M_0 = 2^32 would already exceed 2^-129.
- **Adaptive requests (Section 8.2, not refereed).** If the request is chosen by an adversary with Q oracle queries that fixes it before first querying inside that request's own root phases (a committing adversary), the error is at most (Q + 1)·ε(0) + 3(Q + N_d)²/2^257: below 2^-98.05 at Q = 2^64 and below 2^-82.05 at Q = 2^80 (Theorem A). For an adversary that can change the polynomial after seeing its challenges, the only bound proved adds Q·√Adv_bind (Proposition B), which is vacuous at Q = 2^64. The paper's completeness statements are for fixed requests and do not address this. Section 8.2 is a paper proof by one swarm worker (s10) that no one else has read.
- **Not covered.** Requests outside the committing class get no useful bound. Bernstein's inequality, on which the rows T_5in (energy) and T_Tin rest, is cited and not formalised. The random-oracle model and the random-permutation model for Keccak-f[1600] are assumptions (premise M).

**Implementation status.** The full edit has never run as one piece. Parts of it run in real code at 30 variables: the restart policy on the unedited protocol against an unpatched verifier (s04), and the side digest, the offset oracle, PROTOCOL_VERSION 9 and the response offsets at L2 to L5 with the verifier's subtraction (s01, s02), with restarts (s02). The inner offsets of variant Q, a real format for the schedule-digest binding, and C1 through the planner are not implemented (Section 9). Every code citation of this note is to the unedited revision, and the toy runs one fold only.

**Specification.** F′ is the edited protocol of [soundness-final.md](soundness-final.md), Sections 1 and 2 (E0 to E6, R1 to R11, PROTOCOL_VERSION 9, declared profile (λ_FS, Q_max) = (50, 2^64)). That text is normative. This note refers to its rules by name and does not restate them differently. It proves completeness for exactly that text, with the three derivation points it fixes. The opening-side offsets (u_e, u_H1, u_H2) are keyed at E_h, the side digest after the last absorb before v_pub^(h). The response offsets o^(h) are keyed at F_h, the side digest after fold h's accepted proof-of-work nonce. The successor offsets (u_t, u_F1, u_F2) of C_{W,h+1} are keyed at T_{h+1} = F_h. The norm check is its R7 and Section 6.1.

**Names.** The side digest oracle is H_side, with tag T_SIDE. The tag bytes are "akita-pcs/offset-digest/v9", unchanged. H_dig names only the paper's terminal digest oracle (paper lines 3794 to 3796). "C1" is the configuration; the paper's compatibility condition is written "condition C1 of Definition 9.2" in full. The "published row" is the catalog row `artifacts/schedules/fp32_dense.aks` at revision 999b59f0, not a table of the paper.

**Premises.** These are the only inputs that are not proved in this note, in its two appendices (V2 and HR), or in the notes it uses as stated: completeness.md (Lemmas 6.1 to 6.4, 7.2, 7.3, 7.6 and 7.8 to 7.10), soundness.md 1.3, soundness-fprime.md 0 and 1.1, and soundness-final.md P4.
- **M (model).** H_FS, H_setup, the paper's terminal digest oracle H_dig, the side digest oracle H_side (SHA3-256 under T_SIDE) and H_off (SHAKE256 under T_OFF) are restrictions of one random oracle to disjoint namespaces, hence independent random oracles (soundness-final.md A1 and A2). The request is chosen without access to H_FS, H_dig, H_side or H_off; it may depend on H_setup (Section 1.1). The two ways the concrete derivation departs from ideal offsets are charged in ε, not assumed away (Lemma 1.1).
- **Instantiation (G4), an assumption.** H_FS (spongefish `Keccak`), H_side (SHA3-256) and H_off (SHAKE256) are one sponge function: Keccak-f[1600], rate 136 bytes, capacity 64 bytes, zero initial state. The duplex has no padding, so SHA-3 padding does not separate it from the other two. They are separated by the first 32 bytes of their input: the session identifier, T_SIDE and T_OFF (R11). If Keccak-f[1600] is modelled as a public random permutation, the three are restrictions of one function that is indifferentiable from a random oracle, with advantage at most N(N + 1)/2^513 for N permutation calls (swarm report s09, Corollary C, which quotes the sponge indifferentiability theorem from memory and did not re-derive it). That the transcript sponge is a random oracle on message keys remains A1, the paper's assumption. The published protocol makes the same assumption for H_FS, H_setup (SHAKE256) and H_dig (SHA3-256). No term for sponge-state collisions of H_FS is carried, as in the paper. Completeness is claimed only for requests chosen without oracle access (Theorem 8.1) or by a committing adversary (Section 8.2, not refereed). In the permutation model the bound of Theorem 8.1 gains at most N(N + 1)/2^513, with N the permutation calls of P_256 and the verifier, below 2^-313 for N ≤ 2^100. The design keeps three functions (s09 design A). Keying SHAKE256 by the full absorbed prefix instead of a digest (s09 design B) would remove ε_coll and Lemma 1.2; it is an option for the author and is not analysed here.
- **L (layout).** Seventeen facts about where the code puts cells and in what order it reads them, at Akita revision 999b59f0 (Section 4, L1 to L17). Every part of them that the unedited prover makes observable was measured on 19 real 30-variable transcripts of the published row with no failure (s11). The parts that are model statements or objects of F′ stay premises.
- **K (codec, plan and proof of work).** Five facts read from the same revision and from jolt-transcript 25d87ba (Section 1.2, K1 to K5). K1 to K4 each also hold by a run (s12), and K5 by three (referee-fixes, s12, s13).
- **C (cited results).** Named constants and theorems used as stated in their sources (Section 1.3). The honest digest count is not cited. Lemma 1.2 proves N_d ≤ 50,721,536 from the code's absorb sites when the digest is skipped on proof-of-work search copies, and N_d < 2^42.022 when it is not.
- **Further inputs, listed in Theorem 8.1.** The absorb-site enumeration of Lemma 1.2, which is a code reading outside K and L. The plan-row fields of Section 2.5 beyond caps, bytes and bits. The paper's statement that accepted fold challenges are units (the paper's Section 8.2, line 3782), used in Lemma 3.9(c).

**What the specification needed.** No verifier check fails for the honest prover under soundness-final.md as written. Four points were implicit and are fixed in writing (Sections 2.3 and 2.4). Where soundness-final.md Sections 1 and 2 state a point (E0 for the digest unit, the preview copy and the accepted counter), that text is normative. For admission, previews and P_256, soundness-final.md E6 is normative, and Definition A (Section 2.3) and Section 2.4 restate it.
1. **Terminal admission includes the encoding test.** At T an attempt is admitted only if z_T passes the decoder's bounds (16-bit fit, payload at most 24,576 bytes) and the cap. This is the paper's rule (line 3761) and the code's probe (`fold_grind.rs:100-135`).
2. **Restart from the state after Y_0.** Each root phase of P_256 starts from the prover state Σ_0 after Y_0, and each in-stage attempt runs on a detached preview. The code's prover state cannot be copied, so an implementation rewinds the channel to its entry state, recomputes Y_0, which is deterministic, and checks that it reaches Σ_0 (P1; run by s04 and s02). Without the restart the proof carries discarded messages and the verifier rejects (`accept_toy.log`, 7 of 7).
3. **A preview carries the side digest.** `FoldPreview::new` builds a fresh channel and copies only the sponge (`proof_stream.rs:956-975`). Under F′ it must also copy the live digest d. `FoldWork::commit` must install the preview's d together with its sponge. Its own empty absorb (`proof_stream.rs:945-949`) makes no digest step, because an absorb with empty input does not change d (E0, digest unit). A commit that installs only the sponge rejects every honest proof (`accept_toy.log`, 20 of 20). With d kept inside the sponge object, the copy and the install come with the sponge (both implementation arms, s01 and s02 [run]).
4. **Only the accepted counter enters the live d.** soundness-final.md E0 says that an unaccepted proof-of-work candidate does not change d. The point is load-bearing. A prover whose live digest absorbs every tried counter is rejected whenever the kept counter is not the first one tried (`accept_toy.log`, 18 of 18). With d inside the sponge object, a search still evaluates H_side once per candidate, on a discarded copy (jolt-transcript `src/prover.rs:136-143`). The live d is unaffected, and Lemma 1.2 counts those evaluations.

Convention N is soundness-final.md R7. The binding (92) and P_bind stay unshifted, the prover sends the unshifted z̃_a(r_virt), and the leaf of (90′) subtracts õ(r_virt) on plane 0 only. R7's shifted per-claim bound, R8 (admit and decompose y) and the reduced offset target on the quotient-free route are load-bearing. Dropping any one rejects honest proofs (Sections 3.3, 3.5 and 3.7).

**Numbers.**
- **Configuration C1.** Caps L4 776,026,197, L5 1,603,011,704 (the published row's cap ×1.1, key 2^44), T 1,135,350,370 [measured, `completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv`]. These figures come from revision 999b59f0 plus the archived patch `pricing/planner-probe.patch` (7 files, +217 −16), not from the bare revision (Section 1.3, planner provenance).
- **Size.** The edit adds no message and leaves the planner maximum (73,231 bytes, the catalog row at 999b59f0) and the parser bound (75,163) unchanged. Every measured proof has the response offsets only; no proof with inner offsets exists. Measured on six non-zero inputs over the two arms, proofs are about 70,750 bytes with or without the response offsets: 70,715 to 70,788 bytes unedited and 70,712 to 70,760 edited, each input moving by −32 to +31 bytes (s01, s02) [run]. That the inner offsets leave the typical size unchanged is expected from the wire format (offsets are never sent, and the maximum 73,231 is a bound for any terminal response under the cap) but is not measured. An input whose unedited proof is unusually short loses that: the all-zero input has an unedited baseline of 68,505 bytes in arm A and 68,507 in arm B, and 70,730 bytes with the response offsets in both. 73,231 is the largest size of a proof that passes the terminal cap: fixed sections 49,556, Rice payload at most 22,644, nonces at most 1,031 (s14). It is not a figure of the paper, whose tables list 61.0 KB for a different schedule. Every offset is recomputed and none is sent (R2).
- **Security bits.** The planner prints a schedule minimum of 169.070 MSIS bits. 169.07 is the code's table floor, a lower bound and not a computed minimum; the paper states a 128-bit floor (s14).
- **Policy.** N = 256 root phases, which is prover policy only. Each of L1 to T tries up to 4,096 nonces and keeps the first admitted. N_try,h = 4,096 at every stage, L0 included, is the verifier's accepted nonce width and is already in the plan digest (Section 2.4).
- **Bound.** ε(M_0) = B^256 + ε_pow + M_0·2^-161 + ε_samp + ε_coll, with these terms.
  - B ≤ 0.451487605665, so B^256 ≤ 2^-293.693.
  - ε_pow ≤ 6,419,200·e^-128 ≤ 2^-162.051.
  - M_0·2^-161, the field pool failures before the root loop. M_0 = 0 at C1 (K5), and M_0 ≤ 2^32 − 1 from K2 alone.
  - ε_samp ≤ 91,652,480·(99/2^32)^8 ≤ 2^-176.515, the capped Z_q sampler.
  - ε_coll ≤ N_d²/2^257, digest collisions: at most 2^-172.956 at N_d < 2^42.022, the count with the digest on every proof-of-work search copy, and at most 2^-205.807 at N_d ≤ 50,721,536, the count with the digest skipped on search copies (Lemma 1.2).

  At M_0 = 0 the sum is at most 2^-162.050187 with the first count and at most 2^-162.050939 with the second, both below 2^-162.05. At M_0 = 2^32 − 1 it is below 2^-129 with margin at least 0.517·2^-161 [proved, `completeness-final/final.log` part G: exact rational arithmetic; every printed exponent is certified against a rational bound of the power of two and rounded up]. The 2^-162.05 bound holds for every N_d ≤ 2^42.18, and the 2^-129 bound for every N_d ≤ 2^47.52. The first count is within a factor 1.117 of 2^42.18, so N_d is the tightest input of the headline. The arithmetic of the twelve rows of B and of the three ε terms is also certified by an independent enclosure arithmetic (s19, `swarm/s19-rigorous-numerics/certify.log`). What is certified is the evaluation of each formula, not the formula.
- **Why this is smaller than version 2.** Version 2 charged a pre-root tensor-factor event, 94/q^4 = 2^-121.445. That event cannot happen before the root loop (Section 6.3). It stays inside the per-chain term δ. Version 2 also charged M_0 ≤ 2^20 field messages without a count. K5 shows there are none.

Research note, 24 December 2026, revised the same day for the findings of [referee-final.md](referee-final.md) (change list in `fixes-final/CHANGES.md`), and again for the twenty swarm reports under `swarm/` as settled by `swarm/DECISIONS.md` (D1 to D18; Section 0.1). It completes [completeness-v2.md](completeness-v2.md) (appendix V2) and [hr.md](hr.md) (appendix HR). Those two notes carry the abort bound. This note proves acceptance, closes the referee findings against version 2, aligns the abort bound with the offset derivation of soundness-final.md, and states the final theorem. Nothing here changes an implementation. Every code fact is about the unedited revision whose parts F′ inherits.

**Labels.**
- **proved here.** Proved in this note, with exact arithmetic in `completeness-final/final.py` where numbers enter.
- **proved in V2, HR or a named note.** Proved there and used as stated.
- **cited.** A constant or theorem from a source, used as stated and not re-derived here.
- **read.** A code fact at 999b59f0 (or jolt-transcript 25d87ba). It belongs to premise L or K. The citations that the fixes added are checked line by line against the pristine sources by `fixes-final/code_facts.py`, and again by extraction with mutation tests in `swarm/s13-code-facts/code_facts2.py`.
- **measured.** Output of a program run on the real code, such as the planner. The planner ran on revision 999b59f0 plus the archived probe patch (Section 1.3, planner provenance).
- **sampled.** A toy or simulation run. It is never a proof step.
- **run.** A program run on the real code by a swarm worker, cited by report. A run is one sample of the unedited protocol, or of a stated prefix of the edit. It corroborates a premise and proves nothing about other inputs.
- **Lean.** Machine-checked in one of three Lean files (Section 9), with the stated hypotheses.
- **not refereed.** Written by one worker and read by no one else.

No probability or algebra step of this note is argued, outside Section 8.2, whose remarks 4 and 5 are argued and say so. The list of verifier checks in Theorem 3.10 is read from the paper's Figures 4 and 5, its Section 8.2 and the list in the proof of Lemma 10.7. Paper line numbers refer to `refs/akita.txt`. Code paths are under `crates/` of the pristine checkout `~/.cargo/git/checkouts/akita-deccb47facf8d8da/999b59f` at 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719, whose tracked sources are those of HEAD in `/tmp/akita-w2/akita`. Only the planner runs used `/tmp/akita-w2/akita` with its local patch.

## 0. What this note closes

| Finding | Source | Where closed |
|---|---|---|
| W1: the verdict claims completeness, the theorem bounds abort only | referee-v2-a.md | Theorem 3.10 (acceptance) and Theorem 8.1 |
| W2: "no probabilistic hypothesis" while H_F is assumed and its count unproved | referee-v2-a.md | Section 6. The per-message bound is proved from the codec rule. The count is read from the plan limit |
| W3: Lemma 5.3 fixes the next witness's field cells and then averages over them | referee-v2-a.md | Lemma 5.3′ (Section 5) |
| W4: the printed table does not sum to the printed B | referee-v2-a.md | Section 7, twelve-digit rows, B ≤ 0.451487605665 |
| Item 8: layout facts used but not declared | referee-v2-a.md | Section 4, L1 to L14 |
| G3: the norm check is not written through (90) to (93) | referee-soundness.md | soundness-final.md R7 and 6.1; acceptance in Section 2.2 and Lemma 3.7 |
| G1: no concrete offset oracle | referee-soundness.md | soundness-final.md E0 and E1; completeness side in Lemma 1.1 (ε_coll, ε_samp) and Lemma 3.2 (digest agreement) |
| G2: no recorded Q_max | referee-soundness.md | soundness-final.md 7.1, (50, 2^64). It is a soundness-side condition and enters this note only through the schedule digest, which both sides compute alike |
| W1: "V = A s fixed before fold h−1's nonce" is false | referee-soundness.md | Not used. Lemma 5.3′ needs only that T_h's answers are queried before fold h's attempts |
| Section 12 item 6 of V2: acceptance argued | completeness-v2.md | Theorem 3.10 |
| Section 12 item 7 of V2: tensor factor charged before the loop | completeness-v2.md | Section 6.3. The pre-root charge is zero |
| W2: γ misplaced in (125′) and in Lemma 3.8 | referee-final.md | Section 2.2 display (125′) and Lemma 3.8, now (γ eq̃ + ζ_bin eq̃_Ibin) as in the paper's (125) and the code |
| W3: K4 says commit compares with the preview's starting sponge | referee-final.md | K4: the start fingerprint is taken after the nonce absorb, and the live channel sends the same nonce first |
| G1: N_d ≤ 2^42 has no derivation | referee-final.md | Lemma 1.2: N_d ≤ 50,721,536 counted from the absorb sites (`fixes-final/code_facts.log` part 1), plus the proof-of-work search copies, N_d < 2^42.022 |
| G2: the inputs of ρ_0, ρ_1 are not premises | referee-final.md | L15 to L17 in Section 4; ρ_0, ρ_1 recomputed from them (`code_facts.log` part 2) |
| G4: the joint random-oracle model of three Keccak functions is unstated | referee-final.md | The instantiation line under the premises, repeated in Theorem 8.1. Independence of the three Keccak-based functions is reduced to the random-permutation model for Keccak-f[1600] and R11 (swarm s09). Open: the quoted indifferentiability theorem was not re-derived, and A1 for the transcript sponge is the paper's |
| G5: planner provenance and implementation status | referee-final.md | Section 1.3 (planner provenance) and Section 9 |
| Headline caveat: 2^-129 is the u32 plan limit times 2^-161 | referee-final.md | K5 (M_0 = 0) and Theorem 8.1, stated as a function of M_0 |

### 0.1 Changes after the swarm

Twenty workers reviewed, attacked, machine-checked and partly implemented this note and soundness-final.md. No theorem broke. `swarm/DECISIONS.md` (D1 to D18) settles where reports differ. The table lists what changed here.

| Finding | Source | Where applied |
|---|---|---|
| Two printed exponents were rounded to nearest and false as bounds: B^256 ≤ 2^-293.694 and ε_coll ≤ 2^-205.808 | s05 E1, s19 | 2^-293.693 and 2^-205.807 throughout; `final.py` now certifies every printed exponent and rounds up (D13) |
| "ε(0) = 2^-162.05094" was a rounded value, not a bound | s19 | ε(0) ≤ 2^-162.050939 for the count it referred to |
| The request clause of M could not hold: the root commitment depends on H_setup | s05 E2 | Section 1.1, premise M and Theorem 8.1 (D14) |
| Section 9 contradicted the verdict on K5 | s05 E3 | K5 and Section 9; C1's own plan is now printed (s12) |
| The reason given for k ≠ 1 was withdrawn by soundness-final.md 6.4 | s05 E4 | Section 2.2 |
| Premise list incomplete; check list of Theorem 3.10 unsourced; V2 Lemma 4.2 written for three oracles | s05 G1 to G3 | Premises, Labels, Theorem 3.10, Theorem 8.1 proof |
| A proof-of-work search evaluates H_side on discarded copies when d lives in the sponge object | s05 G4, s02 issue 2 | Lemma 1.2 restated with three counts; ε_coll and ε(0) recomputed (D4) |
| Lemma 5.3′ wording: the stopping time, (A1) in A′_h, o^(h) when the search fails, p > 0 | s05 G5, s15 findings 2 and 5 | Section 5 |
| P_256 pseudo-code placed the tensor and pool line after the stage loop | s05 G6 | Section 2.4 |
| P1 cannot be implemented as "restore Σ_0"; Y_0 is recomputed | s04 issues 1 to 3, s02 issue 3 | Section 2.4, P1 (D10) |
| The code has no zero test on the tensor factor | s04 issue 4 | Sections 2.4 and 6.3, Lemma 3.9(a), Theorem 3.10 |
| Names: H_side and T_SIDE for the side digest; H_dig for the paper's terminal digest; "(48)" was the wrong equation number | D1, s20 B1 and B18 | throughout |
| The three Keccak functions are one sponge function; R11 | s09 | premise M, Section 1.1, Theorem 8.1 (D2) |
| The digest unit decides whether both sides compute one d | s03 O2 to O4, s20 B12 | Lemma 3.2 (D3) |
| (125′) did not say which weights are shifted | s01 item 2, s02 item 4, s20 B20 | Section 2.2 (D6) |
| Attempt counts: the verifier's width against the prover's policy | s20 B4, s04 | Sections 2.1, 2.4 and Theorem 8.1 (D9) |
| R7's bound has a second code site | s20 B2 | Section 2.2 |
| Size and security wording | s14, s01 item 1, s02 issue 1 | Numbers, Sections 1.3, 2.5, 9 (D11, D12) |
| L11, L12, L14 wording; L1 to L17 measured | s11 | Section 4 |
| Codec and plan facts measured; per-target ε_pow | s12 | K1, K3, K4, K5, Sections 6.2 and 6.4 |
| Lemma 1.2 step 4 missed three setup-batch routes | s13 | Lemma 1.2 step 4 |
| The misplaced-γ remark omitted ζ_bin ≠ 0 | s16 | Lemma 3.8 |
| Adaptive requests | s10 | Section 8.2, not refereed (D16) |
| Status, Lean coverage, what runs in code | s01, s02, s04, s15, s16, s18 | Section 9 (D17) |

## 1. Model and premises

### 1.1 Model M

**M (the model of the theorem).** This is soundness-final.md A1 with A2 in its completeness form.
- **Oracles.** H_FS gives challenges and proof-of-work hashes. Its keys encode the full absorbed message prefix and a tag, and a proof-of-work input also encodes its counter. H_setup gives the setup, and H_dig gives the terminal digests of Lemma 10.47, which only deterministic checks read. H_side is SHA3-256 on inputs T_SIDE ‖ d ‖ LE64(|m|) ‖ m, and H_off is SHAKE256 on inputs T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j) (soundness-final.md E0). The five are restrictions of one uniformly random function to disjoint input sets, so they are independent uniformly random functions, with H_off returning an unbounded byte stream. H_side and H_off are never absorbed and never programmed (R2). They are separated from each other and from H_FS by the first 32 input bytes: T_SIDE, T_OFF and the session identifier, which must differ from both tags (R11).
- **Request.** An admitted request is a true opening statement for the schedule (a root commitment to a 30-variable multilinear polynomial over F_q, a point and the claimed value) with its honest witness, passing the structural admission of the schedule (cited, `ledger.md` lines 70 to 78). The polynomial, the point and any prover coins are chosen independently of H_FS, H_dig, H_side and H_off. The root commitment and the claimed value are computed from them and from the setup that H_setup gives, so the request may depend on H_setup. The proof of Theorem 8.1 uses less: the request may depend on every oracle value outside its own root phases, because V2 Lemma 4.2 puts those values in 𝒢. Section 8.2 treats requests chosen with oracle access.
- **Lazy sampling.** Equivalently, each new oracle input receives a fresh uniform answer, independent of all answers at other inputs. Every freshness statement below is this fact applied to inputs that no earlier query used.
- **Finite spaces.** The oracles have infinite domains and H_off returns an unbounded stream. P_256 makes boundedly many queries and reads boundedly many words of each answer, so every event of this note lives on a finite probability space. The Lean statements of Section 9 are over finite spaces for this reason (s15 finding 4).

**M\* (the model of the abort analysis).** M\* is M with two changes.
- H_off is keyed by the full absorbed prefix π_s of the site's key instead of by its digest d_s. So its input is (π_s, ℓ_s, j).
- A Z_q offset whose 8 words are all at least q takes, instead of the eighth word mod q, the entry of an independent uniform table indexed by (prefix, site, coordinate).

Then every Z_q offset is exactly uniform (`final.log` part F) and every window offset is exactly uniform (part A). Offsets at distinct (prefix, site, coordinate) are independent of each other and of H_FS. M\* is the model of completeness.md 2.2, which V2, HR and Lemma 5.3′ use. Lemma 1.1 transfers their bound to M.

### 1.2 Premise K, codec, plan and proof of work [read]

- **K1 (field challenge codec).** A field challenge message of `len` elements of E = F_{q^4} squeezes a pool of B = 4·len + k four-byte candidates, rounded up to whole words. Each candidate is masked to 32 bits and accepted when below q, so it is rejected with probability ρ = 99/2^32 ≤ 2^-25. The pool size takes the least k with (k + 1)(R − L) ≥ 161, where R = 25 and L = ⌈log2(4·len + k)⌉. A message larger than 2^24 bytes is refused (jolt-transcript `src/challenge.rs:1-12, 55-80, 149-187, 365-372`). Failure aborts the prover and rejects on the verifier (akita-transcript `src/proof_stream.rs:800-835`, `src/proof_stream/channel.rs:93-99, 137-139`). Every field challenge message of this schedule has at most 64 elements. No step needs this clause: the bound of Section 6.1 holds at every admissible length (s05 G7). A logged 30-variable run has 498 field messages of lengths 1, 2, 4, 5, 17, 18, 20, 22 and 26; each fails with probability at most 2^-186.0 (`swarm/s12-codec-plan/s12_analysis.log`) [run]. The larger plan multiplicities (1,025, 111, 31 and so on) are fold-challenge group runs, one sampler squeeze each, and are not codec messages (s12). Its count is 1, a relation point or row-index variable count, an extension split-bit count, or the number of polynomials of an opening batch, which is 1 here because the direct schedule opens one request polynomial and then one recursive-witness group per level with no setup group (akita-verifier `src/stages/ring_switch.rs:172-183`; akita-types `src/eor_sites.rs:68-87`, `src/opening_claims.rs:276-285`; akita-params `src/layout/opening_layout.rs:129-134`). F′ adds no field challenge message, because its offsets come from H_off. The compiled codec equals a port of this rule on 4,234 tabulated lengths (s12) [run].
- **K2 (one plan entry per field message).** Every production field challenge is drawn by `grinded_ext_challenges` or `grinded_ext_challenge`. Each call consumes one plan entry through `grind_query` (akita-types `src/transcript_grinding/replay.rs:42-55, 116-129, 212-238`). The only other callers of `ext_challenge` are in `#[cfg(test)]` modules (akita-sumcheck `src/proof_stream.rs:346-347, 499, 641`; akita-transcript `src/proof_stream/tests.rs`). A plan has fewer than u32::MAX expanded entries (akita-params `src/transcript_grinding.rs:33-36, 855-861`), and the verifier requires the plan to be consumed exactly (`replay.rs:627-638`). In three logged runs the verifier's events follow the 519 plan runs one by one, with 498 field messages (s12) [run]. C1's plan has 1,715 expanded entries (E_plan = 1,715, `swarm/s12-codec-plan/plan_C1.log`) [run]; no step of this note uses that count.
- **K3 (proof of work).** A search at target g ∈ [1, 57] tries counters 0, 1, ... below 2^(g+7). Each counter is absorbed, 8 check bytes are squeezed, and the counter passes when the low g bits are zero. The verifier reads a counter of width g + 7 and checks the same predicate (akita-transcript `src/grinding.rs:1-24`, `src/proof_stream.rs:985-1000`; `replay.rs:134-140, 559-576`; jolt-transcript `src/verifier.rs:100-121`). The prover's search runs each candidate on a sponge-only clone of the live state (jolt-transcript `src/prover.rs:136-143`) and then absorbs the accepted counter on the live sponge (`prover.rs:145-164`). In a run over g = 1 to 12 the prover's counter is the least passing one in 96 of 96 searches, and the verifier accepts every passing counter below 2^(g+7), minimal or not (s12) [run].
  - **Targets at C1.** C1's plan has 498 once-only proof-of-work sites, with 16, 288, 180, 1, 7, 4 and 2 sites at g = 1, 2, 3, 4, 5, 8 and 12, and seven fold-work sites with g = 10, 6, 4, 3, 3, 3, 3 at L0 to T. The largest target is g = 12, so a search tries at most 2^19 counters (`swarm/s12-codec-plan/plan_C1.log`, read by `final.py` part F) [run]. soundness-final.md 7.1 derives the same maximum from code constants. Every fold and the terminal has a work entry, so F_h is defined at every level (s20).
- **K4 (attempt order and previews).** At a fold attempt the verifier absorbs the attempt nonce and checks its width (`replay.rs:589-595`, nonce width 12 bits from akita-params `src/transcript_grinding.rs:19-21`), checks the proof of work (`replay.rs:570-576`), squeezes one challenge message per group with no absorb (akita-verifier `src/fold/challenges.rs:13-41`), and then absorbs C_{W,h+1} (akita-verifier `src/fold/mod.rs:275-282`). The prover runs each candidate nonce on a `FoldPreview`. `FoldPreview::new` builds a fresh detached channel, copies only the live sponge state into it and absorbs the nonce word (`proof_stream.rs:960-975`, copy at 967, absorb at 969). `grind` takes the preview's start fingerprint after that absorb and then searches (`proof_stream.rs:985-1001`, fingerprint at 991). For the kept nonce the live channel first sends the same nonce (akita-types `src/transcript_grinding/replay.rs:378`). Then `FoldWork::commit` checks that the fingerprint of the live sponge, which now also holds the nonce, equals the preview's start fingerprint, writes the preview's argument bytes with one empty absorb on the live channel, and installs the preview's sponge (`proof_stream.rs:935-951`, empty absorb at 945-949; called at `replay.rs:393-399`). The prover computes C_{W,h+1} only after acceptance (akita-prover `src/protocol/prove/fold/mod.rs:545-560`). Every nonempty proof message is absorbed once, and an empty one makes no absorb call (`proof_stream.rs:467-475`). The side digest of F′ is specification, not code at 999b59f0 (soundness-final.md E0). The event order nonce, proof-of-work nonce and check, fold challenge, next-witness messages holds at all seven folds of three logged runs, and the cited lines are as stated (s12, s13) [run, read]. The verifier checks only the 12-bit width of a fold nonce: with the prover forced to start at nonce 5, and at nonce 200, all seven levels kept that nonce and the unmodified verifier accepted (s12) [run].
- **K5 (no plan entry before the root loop).** The plan builder starts from an empty run list and appends level 0 first (akita-params `src/transcript_grinding/plan.rs:104, 131-135`). Within a nonterminal level it appends, in this order, an extension-opening-reduction run only when the opening method is the evaluation trace with extension degree above 1 (`plan.rs:203`; `src/layout/params/precommitted.rs:28-30`), a claim-batch run only when the level opens more than one polynomial (`plan.rs:484-501`; `src/layout/opening_layout.rs:137-139`), and then `GrindingRun::fold_response(level)` (`plan.rs:214`). The plan builder validates the schedule first (`plan.rs:101`), and validation rejects a schedule whose level 0 is not subring coefficient packing (`src/schedule.rs:22-24, 662-667, 757-761`). C1's root opens one polynomial (`pricing/security_published.txt` line 14, `num_polynomials: 1`). So the first plan entry is FoldResponse at level 0. By K2 every field challenge consumes the next plan entry, and a request at another site is refused (`replay.rs:116-129`). Hence no field challenge message is drawn before fold 0's attempt nonce: M_0 = 0 at C1. `fixes-final/code_facts.log` part 3 checks each cited line. This is a reading of code, so it is a premise. Later checks ran it. The plan built for the published row starts with FoldResponse at level 0, and a logged 30-variable prove and verify of the published row and the unedited protocol shows no challenge and no nonce before the L0 nonce (`referee-fixes/k5_plan_dump.log`, `k5_events_nv30.log`; again in `swarm/s13-code-facts/code_facts2.log`, facts K5a to K5g) [run]. C1 differs from the published row only in the L5 cap, which level 0's plan entries do not read (`plan.rs:109-141`, s05). C1's own plan was then built and printed: it equals the published row's plan run for run, 519 runs, and its first entry is FoldResponse at level 0 (`swarm/s12-codec-plan/plan_C1.log`) [run]. No prove and verify was run at C1 with the unedited protocol; s02 ran its prefix of the edit with the C1 cap.

### 1.3 Cited results C

Each is used exactly as stated in its source.
- **From the paper.** The gadget lift rule (lines 1381 to 1406), Lemma 3.4 (line 1542), Lemma 7.1(1) (line 3455), Lemma 7.3 (line 3506), Theorem 7.4(1) (lines 3551 to 3554), Theorem 5.1(2) (lines 2492 to 2496), Lemma 6.4 and Proposition 6.5 with their Appendix D.1 proofs (lines 3094 to 3101), and the honest identities named in the proof of Lemma 10.7 (lines 4493 to 4497).
- **Abort-bound inputs, through V2.** ρ_0, ρ_1 and the L2 row bound (`carry/argument.md`). The argument for ρ_0 and ρ_1 is a per-coordinate Hoeffding bound with a union over coordinates and both tails (its line 37). Its inputs are now premises L15 to L17, and `fixes-final/code_facts.log` part 2 recomputes both values from them: ρ_0 ≤ 3.279282523·10^-3 and ρ_1 ≤ 1.478524806·10^-9, below the cited 0.003279282600 and 0.000000001500 [run]. Recomputed from the layout measured on real dumps they are 3.279282522560·10^-3 and 1.478524806338·10^-9 (s11), and an enclosure arithmetic certifies both cited values as upper bounds (s19). The argument itself stays cited. The L2 row bound (its line 39) reads the trace packing and the L2 row count, which are L1 and L2, and the colex law of L11. g_k, the law on I and the second moment (31/128)·Id (`orbit.md` lines 12 to 16, `l5.md` lines 54 and 70, `ledger.md` line 157). The encoding charge and its offset port (`budget.encoding_bound`). The colex inclusion probabilities and fair independent signs (`range.md` H1 and H2). The witness compositions (soundness.md 1.5, `l5.md` Section 2, `schedule/referee/D_notes.md` item 2). The Rice cost formula of completeness.md Lemma 7.8 (`l5.md`). Archive B paths are relative to `work/akita-l3-column-marginal/research/akita-completeness/`.
- **The once-only proof-of-work sites.** 498 per root phase (completeness.md 2.6, from `ledger.md`, soundness-fprime.md U7).
- **The tensor-factor counts.** 22 + 20 + 18 + 17 + 17 = 94 over the five evaluation-trace receivers (`ledger.md` row Z). They enter only δ.
- **Planner outputs.** Caps, bytes and MSIS bits of C1 [measured]. 73,231 bytes is the planner figure of the catalog row at 999b59f0, a maximum over proofs that pass the terminal cap; it is not a figure of the paper (s14). 169.070 is the code's table floor 0.265·638, a lower bound; the paper states a 128-bit per-instance floor (its line 9163) (s14).
- **Planner provenance (G5).** The planner figures come from revision 999b59f0 plus the archived patch `pricing/planner-probe.patch` (7 files, +217 −16), run as `w2_probe` from `/tmp/akita-w2/akita`. I read the whole patch. It adds a probe example and a thread-local switchboard (`honest_fold_policy.rs`, module `w2`), plus three read-only accessors (`fold_linf_cap.rs`, `norm_bound.rs`, `recursive.rs`'s source encoding through the pure `CommittedSourceEncoding::for_producer`). Every behavioural branch it adds sits behind one of the environment flags `W2_K10`, `W2_K9`, `W2_DETONLY`, `W2_PACKED` and `W2_GALOIS`, which the runs here leave unset (`W2_FROM_LEVEL` only narrows where those flags act). In `recursive.rs` the selective-ℓ2 cap is now computed per candidate, but with the flags unset it is the unpatched expression `source_moment.response_l2_sq_cap(...)`, which does not depend on the candidate. The one change that is live is the cap multiplier `W2_CAPMUL_<level>` in `recursive.rs` and `terminal.rs`, which returns the planner's cap unchanged when the factor is 1.0. So the patch is neutral at factor 1.0, and C1 is the planner at factors (1, 1.1, 1) for (L4, L5, T). This is checked by rerunning, not only by reading. The patched planner at factor 1.0 reproduces the archived plan and exactly the schedule rows of the committed artifact `artifacts/schedules/fp32_dense.aks` (`w2_probe published`). The C1 run reproduces `completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv` and differs from the published schedule only in the L5 cap, 1,457,283,367 to 1,603,011,704 (`fixes-final/planner-rerun/`, `code_facts.log` part 6) [run]. A build of the unpatched revision, with its own target directory, gives identical published, plan and fixed outputs (s14) [run].
- **Block length.** LimbGram block_len = 4,096 at L4 and L5 (`pricing/security_published.txt` lines 901 to 905 and 1112 to 1116, read by `soundness-fprime/sis_fprime.py`).
- **Offset counts.** The site lengths of soundness-final.md E1: 619,520 inner Z_q offsets and 245,760 response offsets per verification, from `soundness/cost.log`.
- **Digest count.** Not cited. Lemma 1.2 counts it.

### 1.4 From the concrete derivation to ideal offsets [proved here]

**Lemma 1.1.** Let X be any event of the run of P_256 on an admitted request. Then

|Pr_M[X] − Pr_{M\*}[X]| ≤ ε_coll + ε_samp,  ε_coll := N_d²/2^257,  ε_samp := D·(99/2^32)^8,

where N_d bounds the number of H_side queries of P_256 and D = 91,652,480 bounds the number of Z_q offsets that P_256 derives. Numerically, ε_coll ≤ 2^-172.956 at N_d < 2^42.022 and ε_coll ≤ 2^-205.807 at N_d ≤ 50,721,536 (Lemma 1.2), and ε_samp ≤ 2^-176.515 (`final.log` part F).

*Proof.* The proof passes through one intermediate model, M_1. It is M with H_off keyed by (π_s, ℓ_s, j) and with the capped sampler kept.

1. **M to M_1.** Let Coll be the event that two distinct H_side inputs queried by P_256 receive the same answer.
   - Off Coll, the map from absorbed prefixes to d is injective on the prefixes that P_256 processes. The induction is on the total length of two prefixes π ≠ π′. If both are empty they are equal. If exactly one is empty, its digest is the answer at the 32-byte input T_SIDE, while the other's comes from an input of at least 72 bytes. So the two inputs differ, and the answers differ off Coll. Otherwise the inputs T_SIDE ‖ d(π⁻) ‖ LE64(|m|) ‖ m and T_SIDE ‖ d(π′⁻) ‖ LE64(|m′|) ‖ m′ are equal only if m = m′ and d(π⁻) = d(π′⁻), because d has a fixed 32 bytes and the length field frames m. By induction that forces π⁻ = π′⁻ and so π = π′. Hence the inputs differ, and off Coll the answers differ.
   - The H_off input T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j) has fixed length 84 bytes, so it determines (d_s, ℓ_s, j). Off Coll it therefore determines (π_s, ℓ_s, j). So M and M_1 answer every H_off query of P_256 by the same lazy-sampling rule until Coll occurs. The two runs are identical until Coll, and Coll is defined by the same H_side answers in both, so it has the same probability in both and |Pr_M[X] − Pr_{M_1}[X]| ≤ Pr[Coll].
   - P_256 makes at most N_d distinct H_side queries, so Pr[Coll] ≤ C(N_d, 2)/2^256 ≤ N_d²/2^257.
2. **M_1 to M\*.** In M_1, each Z_q offset reads up to 8 words of a stream at a fresh input, at positions no earlier offset read. So its words are independent and uniform given the past. A repeated derivation of the same (prefix, site, coordinate) returns the same value in M_1 and in M\*, so it is counted once.
   - Let Fb be the event that some offset of P_256 finds all 8 of its words at least q. The models M_1 and M\* read the same words and agree on every offset until Fb. Each offset falls back with probability exactly ρ^8 = (99/2^32)^8 given the past.
   - P_256 derives at most D Z_q offsets. E_0's 262,528 are derived in Y_0. An implementation that recomputes Y_0 in each phase (P1) derives them again at the same (prefix, site, coordinate), which is counted once. In each of the 256 root phases, E_1 to E_5 are derived once each, and T_1 to T_5 only for the kept attempt, because C_{W,h+1} is computed only after acceptance (K4). That is 356,992 per phase (soundness-final.md E1; `final.log` part F). So Pr[Fb] ≤ D·ρ^8.
   - The window offsets read one byte each and never fall back.
3. The two differences add. □

**Remarks.**
- The input set of H_side is not prefix-free: the creation input T_SIDE prefixes every step input. No step uses prefix-freeness. The two kinds differ in length, 32 bytes against at least 72, which is what step 1 uses (s03 O1).
- The step "identical until Coll" is machine-checked on one common finite space: two events that agree off a bad event differ in probability by at most the bad event's probability (`abs_Pr_sub_le_bad`, `swarm/s15-lean-probability/Chain.lean`) [Lean]. Theorem 8.1 uses only one side of the two-sided bound.
- The total variation of one capped draw, ρ^8·(q − 99)/q, and D are confirmed exactly by an independent implementation of the derivation in Rust and Python (s03).

**Consequence.** Every probability bound proved in M\* holds in M after adding ε_coll + ε_samp. In particular the digit laws D1 to D3 (Lean, `offset/lean/OffsetDigits.lean`) assume an exactly uniform Z_q offset, which holds in M\*. In M one capped draw is within ρ^8·(q − 99)/q < 2^-202.965 of uniform in total variation (`final.log` part F), and the whole run of P_256 is within ε_samp. Theorem 3.10 needs neither model, because it holds for every oracle table, including tables with digest collisions and fallbacks.

### 1.5 The honest digest count [proved here from code locations; counts in `fixes-final/code_facts.py` part 1, `swarm/s13-code-facts/code_facts2.py` and `final.py` part F]

E0 makes one H_side evaluation when a transcript object is created, d := H_side(T_SIDE), and one digest step per sponge absorb call with non-empty input (the digest unit of E0). A squeeze, a challenge value and an absorb with empty input make none. How many evaluations a run makes depends on where an implementation keeps d.
- **Digest inside the sponge object.** The specification allows this, and both implementation arms did it (s01, s02). Then every copy of the sponge carries d, and every absorb on a copy is an H_side evaluation. A proof-of-work search runs each candidate counter on a sponge-only clone that absorbs the candidate and squeezes the check bytes (jolt-transcript `src/prover.rs:136-143`, called by `grind` at 145-164). So each tried candidate costs one H_side evaluation on a discarded copy. The live d is unaffected, because only the accepted counter is absorbed on the live or preview sponge (E0).
- **Digest skipped on search copies.** An implementation that steps d only on the live channel and on previews makes no evaluation for an unaccepted candidate. It needs a lazy digest on search clones. Neither arm implemented this.

Lemma 1.1 counts queries, so N_d must cover the form that is implemented. Repeated inputs are counted again, which only overcounts.

**Lemma 1.2.** One run of P_256 at C1 makes at most the following numbers of H_side evaluations.
- (a) **Digest skipped on search copies.** N_d ≤ 256·75,246 + 5·6,291,712 = 50,721,536 < 2^25.6.
- (b) **Digest on every search copy.** N_d ≤ 50,721,536 + 6,419,200·2^19 = 3,365,560,251,136 < 2^41.615.
- (c) **Either way.** N_d ≤ 4,465,382,391,808 < 2^42.022, the code-only count of all honest hash evaluations of soundness-final.md 7.1.

Hence ε_coll ≤ N_d²/2^257 is at most 2^-205.807 under (a), 2^-173.772 under (b) and 2^-172.956 under (c). Theorem 8.1 is stated with (c).

*Proof.* Count one full transcript per root phase. That counts Y_0 again in every phase. An implementation that rewinds the channel and recomputes Y_0 in each phase (P1) makes these evaluations, and one that could save Σ_0 would make fewer.
1. **Creation of the live channel: 3.** d := H_side(T_SIDE), then spongefish absorbs the session identifier and the instance (spongefish 0.8.0 `src/narg_prover.rs:141-153`, `src/duplex_sponge.rs:333-338`). These two absorbs are digest steps (E0, digest unit).
2. **Prover-message absorbs on the live channel: at most 75,163.** The code has four prover-message absorb sites outside `FoldWork::commit`, and each writes at least one byte to the proof. `send_padded` returns before absorbing an empty message (akita-transcript `src/proof_stream.rs:470-475`). The length word writes 4 bytes (`proof_stream.rs:609-613`). `send_nonce` writes a canonical LEB128 nonce of at least 1 byte (`src/proof_stream/nonce.rs:54-63, 72-78`). The live proof of work writes its counter as LEB128 of at least 1 byte (`replay.rs:315`; jolt-transcript `src/prover.rs:147-164`, `src/pow.rs:125-137`). So their number is at most the proof length. Any parsed proof has at most proof_bound_bytes = 75,163 bytes at C1, and an honest proof at most 73,231. The first figure is the planner's model: the fixed sections plus the scheduled caps of the terminal payload and of every nonce (akita-schedules `src/runtime.rs:686-700`; C1 plan TSV). The prover admits a terminal attempt only within the payload cap (`fold_grind.rs:111-120`), and the decoder refuses a larger payload (`tail_segments.rs:42-46`). The fixed sections of a real 30-variable proof are exactly the modelled 49,556 bytes, and that proof has 70,776 bytes with 1,009 prover-message absorbs (s14, s13) [run]. The count keeps the larger 75,163. Step 9 shows that the theorem does not depend on its exact value.
3. **Empty absorbs of `FoldWork::commit`: 7.** One per kept attempt at L0 to L5 and T (`proof_stream.rs:945-949`). Under the digest unit of E0 an empty absorb makes no digest step, so these 7 only overcount.
4. **Public absorbs: at most 73.** Every absorb call site in the non-test sources of the Akita crates is extracted and classified in `swarm/s13-code-facts/code_facts2.log` (facts A1 to A11, A14, A20), each with a mutation that the check catches; the earlier `code_facts.log` part 1 lists the same sites. The empty public message is skipped (`src/proof_stream/channel.rs:80-84`). At C1 (one polynomial, one group per level, six folds and T) the prover-side sites give at most: bind_instance 1; root commitment digest 1 and root point 1 (`akita-prover/src/opening.rs:228-257`); a group point and a scalar-openings record per fold level, 6 + 6 (`fold/mod.rs:247, 260`); an EOR prefix per fold level and at T, 7 (`akita-types/src/eor_sites.rs:106`); the terminal point and opening, 2 (`suffix.rs:252, 290`); one claim per sum-check, at most 7 per fold level (two product stages, `digit_range.rs:169-177`; both branches of the leaf, `fold/sumcheck.rs:353, 404`; Stage 2 and Stage 3, `593, 804`; the EOR, `opening_reduction.rs:112`; a seventh call site, `setup_batch/mod.rs:32`, is on the standalone channel) plus the terminal EOR, 43; and the Stage 3 setup record of an offloaded fold, at most 6 although C1 has none (`stage3_sites.rs:30`). Three routes run only when the proof carries a setup batch, which C1 does not: `bind_outer_statement` on the main channel (`execution.rs:371`, `fold/sumcheck.rs:722`, absorbing at `setup_claims/transcript.rs:132`); the Stage 3 slot through `bind_outer_prefix` (`fold/sumcheck.rs:681`, `setup_claims/transcript.rs:172`), which takes the place of that fold's ordinary slot absorb; and `prove_setup_batch` (`akita-prover/src/setup_batch/mod.rs:16-51`), which proves one sum-check on its own channel (`setup_claims/transcript.rs:98-99`). The logged 30-variable prove builds one channel and makes 40 public absorbs, none outside the families counted above (`code_facts2.log` R3, R10) [run].
5. **Previews: 5 per fold attempt.** A preview builds a detached channel (3 evaluations, `proof_stream.rs:965-966`), absorbs the nonce word (969) and the accepted counter (992). Under F′ the preview copies the live d (verdict point 3), so the 3 construction evaluations are not needed. Counting them only overcounts. P_256 makes 256·(1 + 6·4,096) = 6,291,712 attempts. The logged run made 7 previews for 7 kept attempts, so the count for discarded previews rests on the code structure, not on a run (s13).
6. **Sum for (a).** Per transcript 3 + 75,163 + 7 + 73 = 75,246. So N_d ≤ 256·75,246 + 5·6,291,712 = 50,721,536 (exact integer, `code_facts.log` part 1; recomputed from extracted values in `code_facts2.log` R12).
7. **Search copies, (b).** P_256 makes at most 256·(1 + 6·4,096 + 498) = 6,419,200 proof-of-work searches (Section 6.4). A search at target g tries at most 2^(g+7) counters, and the largest target of C1's plan is g = 12 (K3). So a search evaluates H_side on at most 2^19 discarded copies. The absorb of the accepted counter on the live or preview sponge is already counted in steps 2 and 5. Adding 6,419,200·2^19 gives (b). With each search charged at its own counter width from the plan, the candidates number 15,461,777,408 < 2^33.85 instead (`final.log` part F; s04). The lemma keeps the larger figure.
8. **The round figure, (c).** soundness-final.md 7.1 bounds every hash evaluation of the honest prover under P_256 by H(256) = 6,419,200·2^19 + 256·1,411,072 + 256·2^32 = 4,465,382,391,808 < 2^42.022, using only the code's limit of 2^32 on plan entries. Since 50,721,536 ≤ 256·2^32, the count (b) is at most H(256). The theorem uses this figure, so that both documents quote one count (D4).
9. **Sensitivity.** The 2^-162.05 bound of Theorem 8.1 needs N_d ≤ 4,990,591,960,918, which is at least 2^42.18, and the 2^-129 bound needs N_d ≤ 2^47.52 (`final.log` part G). Count (c) is within a factor 1.117 of the first threshold. Under (b) the bound survives any per-transcript live count below 2^32.56, and under (a) below 2^34.18, against the 75,246 used. An error in the proof-byte model of step 2 would have to exceed a factor 2^16 to matter. □

The verifier recomputes the prover's live chain on an honest proof, so it adds no new H_side input.

## 2. The protocol, the admission predicate and the policy

### 2.1 F′ by reference

F′ is variant Q plus response offsets. Every edited row is listed in Section 3.4.

The normative text is soundness-final.md Sections 1 and 2. It replaces soundness.md and soundness-fprime.md for the direct schedule. The table names the parts this note uses.

| Part | Specification | Source in soundness-final.md |
|---|---|---|
| Side digest d | SHA3-256 under T_SIDE (oracle H_side). Digest unit: one step per sponge absorb call with non-empty input, on that call's whole input in absorbed, word-padded form, with length framing; an absorb with empty input, a squeeze, a challenge value, an unaccepted proof-of-work candidate and the 8 check bytes do not change the live d; cloning the transcript clones d | E0 |
| Offset streams | X_{s,j} = SHAKE256(T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j)), chunk j = ⌊i/4096⌋ | E0 |
| Samplers | windows by one byte each, exactly uniform; Z_q by the first of 8 words below q, else the eighth word mod q | E0 |
| Keys | E_h after the last absorb before v_pub^(h); F_h after fold h's accepted proof-of-work nonce; T_{h+1} = F_h | E1 |
| Sites | inner u_t, u_F1, u_F2 (T_h), u_e, u_H1, u_H2 (E_h); response o^(h) at L2 to L5 in W_2 = [−136, 119], W_3 = [−16, 15], W_4 = W_5 = [−32, 31]. The per-level window table is normative for this schedule. Both implementation arms found one rule that reproduces it, the low balanced digits of the response base that fit one byte; the rule is informative (D7) | E1 table |
| Prover | decompose the shifted values; commit the digits ŷ of y = z + o^(h); test the range (147) on y and the cap S_max on z, with no dropped carry | E2, R8 |
| Rows | (104′), (104″), (105′), (106′), (47′) and its unchanged last relation K_2 ξ_2 = p, (102′), (103″), (100′), (101′); the response read is z = G_{b_z}ŷ − o^(h) at L2 to L5 | E3 |
| Ring reduction | lift route with unreduced offset products; quotient-free route with reduced κ kernels for the inner offsets | E3 |
| Stage 2 and norm | realization (b), (125′); the norm check (81′) to (93′) | E4, 6.1 |
| Requirements | R1 to R11 | Section 2 |
| Verifier constants | B′_0 = 63, B′_1 = 32, block_len 4,096; the schedule digest binds the profile, the caps and (50, 2^64), which for the new items needs a format change and is open (soundness-final.md 2.1); the accepted nonce width N_try,h = 4,096 at every stage is already in the plan digest; PROTOCOL_VERSION 9, tags v9. N = 256 is prover policy. Whether to bind it into the schedule digest is an open design choice (Section 2.4) | E5, R10 |
| Method per level | coefficient packing at h ∈ {0, 1} (quotient lift); evaluation trace at h ≥ 2 and T (quotient-free) | Section 0; paper (127), line 3714 |

T, L0 and L1 carry no response offset. T carries no variant Q offset either (R1).

**Open byte-level choices.** The linear coordinate order inside an inner-offset site is not fixed by the specification and can be fixed only against the code when the inner offsets are implemented (s03 O10, D5). The other choices are listed in soundness-final.md and in `swarm/s20-normative-spec/spec.md` items B9 to B16. Lemma 3.2 needs only that prover and verifier use the same rule, whichever it is.

### 2.2 The shifted norm check, convention N (soundness-final.md R7 and 6.1)

This is soundness-final.md 6.1 and E4, restated with this note's names. Here r_v is that document's r_virt and ẑ_a is its v_a. It applies at L4 and L5, the Euclidean levels. They use the digit-expanded route, because the direct route fails max{U′_dir, S_max} < q (84′). Write w := w^(h+1), b := b_z = 64, δ_f = 2, and N_A for the response length. Embed u ∈ [N_A] in {0,1}^μ′ in the scheduled order of π (line 3037) and write o(x) := o_u at the image of u and 0 elsewhere. The committed limbs are the digit planes of ŷ, the digits of y = z + o, stored unshifted. The offset is subtracted on plane 0 only, in three places (z_u^Z, the claim tables and the leaf).

```
(81′)  z_u^Z := Σ_{a<δ_f} b^a w(π(u,a)) − o_u
(82′)  E′_int(ŷ) := Σ_u (z_u^Z)²;  z_u^Z mod q is coordinate u of z = G_{b,m_A} ŷ − o
(83′)  E′_int(ŷ) = E_resp ≤ S_max, E_resp in the canonical width of S_max (line 3031)
(84′)  U′_dir := N_A·2,111²;  the direct route only if max{U′_dir, S_max} < q
(86′)  z_a(x) := w(π(x,a)) on [N_A], 0 elsewhere;  z′_0 := z_0 − o,  z′_a := z_a for a ≥ 1
         p′_{t,a,a′} := Σ_{u∈I_t} z′_a(u) z′_{a′}(u)
(87′)  |I_t|·B′_a·B′_{a′} < q/2,  B′_0 = 63, B′_1 = 32
(R7)   reject unless |p̄′_{t,a,a′}| ≤ |I_t|·B′_a·B′_{a′}   (E5, at stages/physical_l2_norm.rs:182-197; shape validation at akita-params sis/physical_l2.rs:220-241, 250-316)
(88′)  E_resp = Σ_t ( Σ_a b^{2a} p̄′_{t,a,a} + 2 Σ_{a<a′} b^{a+a′} p̄′_{t,a,a′} )
(90′)  P′_norm(x) := Σ_{t,a≤a′} ζ_pair^{idx(t,a,a′)} 1_{I_t}(x) z̃′_a(x) z̃′_{a′}(x),  C′_norm := Σ ζ_pair^{idx} p′_{t,a,a′}
         one sum-check of Σ_x (P_rng(x) + ζ_norm P′_norm(x)) = C_rng + ζ_norm C′_norm, ending at r_v
         P → V: s_claim = s̃(r_v) and ẑ_a := z̃_a(r_v) for a < δ_f   (unshifted planes)
         V uses z̃′_0(r_v) := ẑ_0 − õ(r_v), z̃′_a(r_v) := ẑ_a for a ≥ 1, with õ(r_v) = Σ_{u∈[N_A]} eq̃(r_v,u) o_u
(92)   Σ_a η^{a+1} ẑ_a = Σ_{u∈[N_A]} Σ_a η^{a+1} eq̃(r_v,u) w(π(u,a))     (the paper's (92), unchanged)
(93′)  Σ_x (P′_base(x) + P_bind(x)) = C_base + C_bind;  P_bind(x) := m_bind(x)·w(x), m_bind(π(u,a)) := η^{a+1} eq̃(r_v,u),
         C_bind := Σ_a η^{a+1} ẑ_a, both unchanged;  P′_base from (125′)
(125′) g(x) := m_τ(x)(w̃(x) − ũ(x)) + m_tr(x) w̃(x) + m_bind(x) w̃(x) + (γ eq̃(r_v,x) + ζ_bin eq̃_Ibin(r_v,x)) w̃(x)(w̃(x)+1)
         claim V^Q + C_bind + γ·s_claim;  ū(π(u,0)) := o_u at plane-0 response cells, 0 elsewhere
         last round at r_2:  (v_W − ũ(r_2))·m_τ(r_2) + v_W·m_tr(r_2) + (γ eq̃(r_v,r_2) + ζ_bin eq̃_Ibin(r_v,r_2))·v_W(v_W + 1) + v_W·m_bind(r_2)
         the paper's m_τ1 of (125) is m_τ + m_tr (soundness-final.md E4)
```

Without the binding (at L2 and L3), C_bind and m_bind are absent and (125′) is soundness-final's (125′) as printed in E4. soundness-final.md writes V_{α,τ1} for the target that this note calls V^Q.

- **Which weights (125′) shifts (D6, corrected after the final check).** m_τ is `eval_flat_at_point` (rows consistency/fold-evaluation, A, B, D) plus the compression weight; the trace weight m_tr (scalar row, ê cells only) and m_bind multiply w̃ unshifted. The paper's m_τ1 of (125) is m_τ + m_tr (soundness-final.md E4). An earlier wording of this rule listed only the A, B and D rows and omitted the consistency (fold-evaluation) row, which reads the response and is shifted. In the code the shifted part is the relation oracle, w̃·(relation weight + coefficient-packing weight) + compression oracle (akita-verifier `src/stages/stage2.rs:309-310`), whose relation weight at L2 to L5 is `eval_flat_at_point` (`stage2.rs:278-284`; `src/relation/evaluation.rs:32-48`); the coefficient-packing weight belongs to L0 and L1, which have no response offset (s01). The evaluation-trace weight of the scalar row (`stage2.rs:311-317`) and the norm binding m_bind (`stage2.rs:318-327`) multiply w̃ unshifted. The scalar row reads only opening digits (paper (99), lines 3229 to 3231), and the code's trace weight is supported on the ê segment only (akita-verifier `src/relation/evaluation_trace.rs:21, 444-466`; soundness-final.md E4 lists the traced lines) [read], where ū is 0. So Σ_x ū(x)·m_tr(x) = 0 on the cube, the Boolean sum is the same with or without the shift of that term, and the scalar row's target is part of V^Q. Off the cube the two readings are different polynomials, so an implementation must take this one. Both implementation arms chose it independently, and their proofs verify (s01 item 2, s02 item 4) [run].
- **R7 has two code sites (s20 B2).** The per-claim bound at `stages/physical_l2_norm.rs:182-197` and the shape validation at akita-params `src/sis/physical_l2.rs:220-241, 250-316`, which the verifier calls first (`physical_l2_norm.rs:166-167`) and which hard-codes (b/2)² for block selection, (87) and U_dir. Both must use B′_0 on plane 0. At C1 the outcome is the same either way, because 4,096·63² < q/2 and U_dir ≥ q already.

- **Why N is sound.** soundness-final.md Proposition G3 (6.2) proves it. (92) ties ẑ_a to the committed planes, the leaf evaluates the planes of z′ = Gŷ − o, and so the check certifies ‖Gŷ − o‖², the response that the rows read (R5).
- **The alternative S** is the second row of soundness-final 6.4. There the binding is shifted and the prover sends ẑ_0 − õ(r_v), which the leaf uses as is. It is equally sound, and equally complete (`accept_toy.log`, 20 of 20 accepted). F′ fixes N.
- **The mixtures fail.** These are the k = 2 and k = 0 rows of soundness-final 6.4, seen from the completeness side. A verifier that shifts the whole linear term while the leaf subtracts õ, a verifier that subtracts õ from an already shifted evaluation, and a leaf that omits õ each reject every honest proof of the convention-N prover (`accept_toy.log`, 20 of 20 each). A prover and verifier that agree on k = 0 or k = 2 accept, so completeness gives no reason to prefer k = 1. R7 fixes k = 1 because the quoted soundness theorems need condition C1 of Definition 9.2 as written (soundness-final 6.4). A mismatch is not a soundness attack, because the extractor reads only sibling differences, in which k·o cancels (soundness-final 6.4). In real code, a verifier with k = 0 at the leaf, and one without ũ in the relation term, each reject the honest proof (s01, s02) [run].

### 2.3 Definition A (admission)

A fold attempt at stage h ∈ {L0, ..., L5} is admitted when all of the following hold.
- (A1) Its proof-of-work search finds a counter. A failed search is not a rejection. It aborts P_256.
- (A2) Every fold-challenge sampler of the attempt succeeds.
- (A3) Every coordinate of the tested value lies in [−M, T] of (147) (lines 4419 to 4422) for the stage's response base and depth. The tested value is z_h at L0 and L1, and y_h = z_h + o^(h) at L2 to L5.
- (A4) At L4 and L5, ‖z_h‖² ≤ S_max,h.

A terminal attempt is admitted when (A1) and (A2) hold and the following two conditions hold.
- (T1) Every coordinate of z_T fits i16 (and the z_linf_cap when the schedule sets one; C1 sets none at T, s11 [run]), and the canonical Rice payload of z_T has at most 24,576 bytes.
- (T2) ‖z_T‖² ≤ cap_T.

This is Definition 10.5 (lines 4433 to 4441) with F′'s tested value, and the terminal rule of line 3761. The intervals are those of completeness.md 2.1. Every predicate reads only the stage input S_h and the attempt's own answers. (A3) and (A4) are R8: the range on y, the cap on z. A prover that tested the cap on y would be rejected whenever ‖y‖² ≤ S_max < ‖z‖² (s20 B3). Both implementation arms follow this definition.

### 2.4 Policy P_256

```
compute everything before fold 0's first attempt; record the prover state Σ_0   (history Y_0)
for n in 0 .. 255:                                              (root phase n)
    start from Σ_0
    run the fold-0 attempt with nonce n; if not admitted, continue
    for stage in L1, L2, L3, L4, L5, T:
        for k in 0 .. 4095: run attempt k on a detached preview; keep the first admitted
        if none is admitted, continue with the next n
        commit the kept attempt to the live state and continue the stage
    at any point of the phase: if a tensor factor is zero or a field pool runs out, continue with the next n
    output the live argument string
abort
any proof-of-work search failure: abort
any field pool failure during Y_0: abort
```

- **P1 (restart).** Σ_0 is the transcript sponge, the side digest d, the argument string and the plan cursor after Y_0. A root phase starts from Σ_0 with the prover's private state as it was after Y_0. In the code that private state cannot be copied, so an implementation rewinds the channel to its entry state, recomputes Y_0, which is deterministic, and checks that it reaches Σ_0. Either way every message of the failed phase is discarded. An implementation may recompute Y_0 in each phase. Lemma 1.2 counts it that way.
  - **What the code needs [read, s04; run, s04 and s02].** After Σ_0 the prover consumes state that no API copies: commitment material (`ring_relation.rs:231-241`), the witness handle (`prove/fold/mod.rs:546`; `execution.rs:166, 200`), prepared opening and accepted fold handles without a `Clone` bound (`backend/traits.rs:24-29`) and the backend session (`execution.rs:95`). spongefish 0.8.0 `ProverState` is not `Clone` and its argument string is append-only (`narg_prover.rs:61-64, 82, 86`), so a rewind builds a new channel object. That object has new private coins. Akita draws none, but a caller that does would lose them on a restart. The restart relies on Y_0 being deterministic, which holds for the CPU backend: the check that fold 0 is reached in Σ_0 passed in every restarted phase (s04). Exhaustion and field-pool failure share error values with other failures in the code, so a restart needs its own flag, and `ProverGrinding.invalid`, `serialized_nonce_bytes` and the backend session must be reset too (s04).
  - **Tensor factor.** The restart on a zero tensor factor is specification. The code at 999b59f0 has no zero test on the factor in prover or verifier (Section 6.3).
- **P2 (previews).** An attempt runs on a copy of the live sponge and of the live d (K4, E0). The preview absorbs the attempt nonce and then the accepted proof-of-work counter into both. Tried counters that fail are absorbed only on discarded copies. A rejected attempt leaves the live state unchanged. For the kept attempt, `FoldWork::commit` installs the preview's sponge and the preview's d. The empty absorb that `commit` makes on the live channel is overwritten with them.
- **P3 (output).** The output is the live argument string of the completed phase. It holds Y_0's messages and, for every stage, only the kept attempt's messages.

This is V2's policy (completeness-v2.md Section 3) with P1 to P3 stated. The counts are unchanged, 6,291,712 fold attempts and 6,419,200 proof-of-work searches.

**Attempt counts (D9).** The verifier accepts a fold nonce of 12 bits at every stage, L0 included: N_try,h = 4,096 for every h, already bound by the plan digest (`transcript_grinding.rs:41-55`). N = 256 root phases is prover policy only. P_256 never emits a fold-0 nonce in [256, 4,095], which the verifier would accept; the unedited prover searches 4,096 nonces at fold 0 like every level and has no restart (`fold_grind.rs:101, 191-204, 447`). Nothing binds N = 256. That is why the restart needs no verifier change (s04 [run]). Whether to bind N into the schedule digest is an open design choice: binding it changes the descriptor on both sides, and not binding it needs no verifier change. No step of this note depends on the choice.

### 2.5 Configuration C1

Rows of `completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv` [measured, revision 999b59f0 plus the archived probe patch, rerun in `fixes-final/planner-rerun/`; Section 1.3].

| Level | Method | Fold blocks × positions | Response base × depth | Admitted interval | Opening base × depth | Route | Cap |
|---|---|---|---|---|---|---|---|
| L0 | packing, lift | | 2^3 × 6 | [−149796, 112347] | 2^3 × 11 | | |
| L1 | packing, lift | | 2^4 × 3 | [−2184, 1911] | 2^4 × 8 | | |
| L2 | trace, quotient-free | 30 × 1024 | 2^4 × 3 | [−2184, 1911] | 2^4 × 8 | ℓ∞ | |
| L3 | trace, quotient-free | 12 × 512 | 2^5 × 2 | [−528, 495] | 2^5 × 7 | ℓ∞ | |
| L4 | trace, quotient-free | 8 × 256 | 2^6 × 2 | [−2080, 2015] | 2^6 × 6 | ℓ2, LimbGram | 776,026,197 |
| L5 | trace, quotient-free | 7 × 128 | 2^6 × 2 | [−2080, 2015] | 2^6 × 6 | ℓ2, LimbGram | 1,603,011,704 |
| T | terminal, clear | 5 × 128 | | 16,384 coordinates, Rice low bits 8, payload ≤ 24,576 bytes | | ℓ2 | 1,135,350,370 |

Planner maximum 73,231 bytes (the catalog row's figure, not the paper's) and parser bound 75,163 bytes, both unchanged by the edit. MSIS bits 169.070 at folds 0 to 2, 173.840 at fold 3, 195.835 at fold 4 and at T; 169.070 is the code's table floor, a lower bound (s14). The schedule has no offloaded edge (`recursive_stage3 = [0, 0, 0, 0, 0]`). The L5 radius under the ×1.1 cap is 64·13²·1,603,011,704 = 17,338,174,590,464 ≤ 2^44, inside its key with 1.444% of room, and an independent Euclidean estimate reproduces 173.840 and 195.835 at the keys (s14) [exact].

## 3. Acceptance (Task 1)

Fix the oracles and an admitted request. Suppose P_256 outputs a proof π. Then root phase n completed for some n < 256. Every stage kept an admitted attempt, no proof-of-work search failed, no field pool ran out, and no tensor factor was zero (P_256 restarts on one; Section 6.3 says what the code does). Write w^(h+1) for the successor witness of fold h in that phase.

### 3.1 Sum-check completeness [proved here]

**Lemma 3.1.** Let g be a polynomial on E^μ of degree at most ℓ in each variable and T = Σ_{x∈{0,1}^μ} g(x). The honest prover of Figure 2 makes every round check and the final check pass, for every challenge sequence.

*Proof.* The round-j message is s_j(X) := Σ_{x_{>j}} g(r_{<j}, X, x_{>j}). It has degree at most ℓ. s_1(0) + s_1(1) = T, and s_j(0) + s_j(1) = s_{j−1}(r_{j−1}) by definition. The last claim is s_μ(r_μ) = g(r). Any message format that encodes s_j (standard or compressed) passes the same checks. □

Every sum-check below is applied to a polynomial assembled from multilinear tables. Its final check compares the last claim with g(r) computed from the tables' values at r. Those values are either public, computed by the verifier, or sent by the prover as the true values. So each final check holds once the claimed sum is the true sum.

### 3.2 Transcript and offset agreement [proved here, from K4, P1 to P3 and the digest unit of E0]

**Lemma 3.2.** V reads from π exactly the messages that P's live channel absorbed in phase n, in the same order. After each message, V's sponge state equals P's live sponge state, and V's side digest d equals P's live d. Every challenge, every inner offset and every response offset that V computes equals the value P used.

*Proof.*
- **Digest unit.** The lemma depends on E0's digest unit: one digest step per sponge absorb call with non-empty input, on that call's whole input in absorbed form, and none for an empty absorb. The sponge cannot tell a message from the same bytes split over two calls, or with an empty call in between, but d can: the three give three different digests (s03 O2 and O3, [run]). Prover and verifier make the same calls with the same boundaries, because the transcript layer's message encoding fixes the calls on both sides. The one call that only the prover makes is the empty absorb of `FoldWork::commit` (`proof_stream.rs:945-949`), and an empty absorb does not change d.
- By P1 the live channel of phase n starts from Σ_0, sponge and d together. Its argument string is Y_0's messages followed by phase n's live messages.
- By P2 and K4 a rejected attempt never touches the live sponge or the live d. For the kept attempt, `FoldWork::commit` checks the live fingerprint and installs the preview's sponge and d. The preview's sponge holds the kept nonce word, the accepted counter and its 8 check bytes on top of the live sponge. Its d holds two steps on top of the live d, the nonce word and the accepted counter, because a squeeze and a failed counter do not change it (E0). A failed counter is absorbed only on a search clone, which is discarded; if d lives in the sponge object, the clone's d is discarded with it. So after commit the live pair (sponge, d) is that of a channel that absorbed the live prefix, the kept nonce and the accepted counter.
- By P3, π is that argument string. V replays the same plan (K2) and absorbs the same messages, so the sponges agree by induction on messages. V updates d on exactly the same absorbs with the same word-aligned bytes. It absorbs the nonce word and the counter it reads, and every other message it reads or recomputes. So the digests agree by the same induction.
- H_FS answers are functions of the sponge state and a tag. Each offset of site s is a fixed function of d_s and the site tag ℓ_s (E0). The key d_s sits at the same message position on both sides. For E_h it follows the last absorb before v_pub^(h), and for F_h = T_{h+1} it follows fold h's accepted counter (E1). The samplers are deterministic and total, and the schedule digest, which binds every tag, window and sampler, is the same on both sides (R4, R10). So V's offsets equal P's, whatever the oracle tables are.
- The admission of the kept attempt was evaluated on the preview, whose sponge and d equal the live ones after commit. So the challenges and the response offset that admission saw are the ones V recomputes. □

**Checks [sampled, `accept_toy.log`].** The toy keeps a SHA3-256 side digest and draws its offsets from SHAKE256 at the E0 keys. Three wrong provers are rejected. The first absorbs its rejected nonces into the live transcript (7 of 7 runs with a rejected attempt). The second commits the sponge but not d (20 of 20). The third lets its digest absorb every tried counter (18 of 18 runs whose kept counter is not the first tried). The toy's messages are not word-aligned and it has no empty absorb, so it does not exercise the digest unit.

**Checks in real code [run, s01 and s02].** Both implementation arms keep d inside the sponge object, and their verifiers recompute o^(h) at L2 to L5 from their own d at F_h. Four inputs per arm verify at 30 variables, and s02's proofs verify after forced restarts. That exercises the lemma for the response sites only. The keys E_h and T_{h+1} are never read in code, because no inner offset is implemented. The digest and stream derivation itself agrees between an independent Rust crate, a Python reference and the documents' script on 167 vector lines (s03).

### 3.3 Decompositions and carry conditions [proved here; numbers in `final.log` parts A and B]

**Lemma 3.3.** The following hold in the completed phase.
- (a) **Field digits.** Every opening or commitment digit vector t̂, ê is the balanced base-b decomposition with δ = ⌈log_b q⌉ digits of the lift x̃ of its Z_q value x, and G x̂ = x̃ ≡ x (mod q). This uses q ≤ b^δ, which the choice of δ gives and `final.log` part A checks for every base of C1.
- (b) **Binary digits.** Every compression digit vector û_1, v̂_1, ξ_2 is the negative-binary decomposition with 32 digits in {−1, 0}, and G_{−2} x̂ ≡ x (mod q). Here G_{−2} has weights 2^a on digits in {−1, 0}, as the interval of the proof below requires; it does not have weights (−2)^a (s16).
- (c) **Response digits.** At L2 to L5, ŷ is the exact balanced decomposition of y = z + o into δ_f digits, G_{b_z}ŷ = y over Z, and the dropped final carry of `finalize.rs:769-790` is zero. At L0 and L1 the same holds for z.
- (d) **Integer size.** |z_h| ≤ R_h·31·b_{h−1}, where R_h is the number of fold rows and b_{h−1} the digit base of S_h. This is 14,880 at L2, 5,952 at L3, 7,936 at L4, 13,888 at L5 and 9,920 at T. All are below q/2, so z_h is the centered representative of the ring response, and z_h and y_h fit i32.
- (e) **Norm claims.** At L4 and L5, |p′_{t,a,a′}| ≤ 4,096·B′_a·B′_{a′} ≤ 16,257,024 < q/2. So the centered lift p̄′ is the integer inner product, and R7 passes.
- (f) **Norm value.** E_resp = ‖z_h‖² ∈ [0, S_max,h], which fits the published width, 30 bits at L4 and 31 bits at L5.
- (g) **Terminal.** |z_T| ≤ 9,920 < 2^15.

*Proof.*
- (a) The paper's lift rule (lines 1381 to 1406) takes T = min(T_δ, ⌊q/2⌋) and proves x̃ ∈ [−M_δ, T_δ]. The code's threshold `decompose_centering_threshold` (akita-algebra `src/ring/cyclotomic/decomposition.rs:16-32`) equals the paper's T for every opening base of C1, namely 8 with depth 11, 16 with 8, 32 with 7 and 64 with 6 (`final.log` part A). A balanced expansion of an integer in [−M_δ, T_δ] has exactly δ digits.
- (b) For b = 2, T_32 = 0 and M_32 = 2^32 − 1. So x̃ ∈ [−(q − 1), 0] ⊂ [−M_32, 0] (`final.log` part A).
- (c) By (A3), y lies in [−M, T] of (147), the set of integers with δ_f balanced digits. So the digit loop ends with carry 0.
- (d) Each committed cell of S_h is a packed digit, a single d or a pair value a + b or b − a (L2). So |s| ≤ b_{h−1}. Each fold row has 31 nonzero ±1 entries (L11), so |z[p]| ≤ R_h·31·b_{h−1} (L1). The values are in `final.log` part A.
- (e) ŷ_0 ∈ [−32, 31] by (c), o ∈ [−32, 31], so |ŷ_0 − o| ≤ 63. Also |ŷ_1| ≤ 32. The block is 4,096 (C). The bound 4,096·63² = 16,257,024 is below ⌊q/2⌋ = 2,147,483,598 (`final.log` part B). The bound |digit − o| ≤ b − 1 needs o inside the digit window. That holds at L4 and L5, the only levels with a norm check. At L2 the window W_2 = [−136, 119] spans two base-16 digits and the bound does not apply; no check uses it there (s16).
- (f) By (A4) and (c). The bit lengths are 30 and 31 (`final.log` part B).
- (g) By (d). □

**Check [sampled].** An attempt admitted on z with y out of range and the carry dropped is rejected at (88′) in 6 of 6 toy runs (`accept_toy.log`). This is the R8 hazard.

**Machine-checked [Lean, `swarm/s16-lean-algebra/Accept.lean`].** The δ-digit balanced expansion with carry for every integer; zero carry and G x̂ = x on [−M_δ, T_δ], and the converse; that the paper's lift lands in that interval when q ≤ b^δ; Σ_a b^a x̂_a − o = x for every x and o in Z_q; C1's depths and intervals; the top-digit range after the offset; B′_1 = b/2 and B′_0 = b − 1; the claim bound, the unique lift when 2B < q, 2·4,096·63² < q and |z_u^Z| ≤ 2,111. Parts (d), (f) and (g), and that the code's digit loop and gadget match the Lean definitions, are not in Lean.

### 3.4 The rows of Figure 5 [proved here, relative to the identities named in Lemma 10.7]

**Lemma 3.4.** Every ring row of fold h, as edited, holds exactly for the honest witness in its native ring.

*Proof.* Each unedited row is an exact identity for the honest witness. The proof of Lemma 10.7 (lines 4493 to 4497) names them ("the commitment equations, opening-method partial-evaluation equations ... are then exact identities for the honest witness"). Each follows from R_q-linearity of the definitions. t_i := A s_i and z := Σ_i c^A_i s_i give Σ_i c^A_i t_i = A z, and e_i := ⟨a, f_i⟩ with f_i = G_{b_g,M_g} s_i gives Σ_i c_i e_i = aᵀ G_{b_g,M_g} z. At L2 to L5 the inner gadget is the identity (`inner=base2^k x1`, soundness-fprime.md 0). Each edit replaces a value by its offset decomposition and moves the offset to the target. The table shows that the substitution returns the unedited row.

| Row | Levels | Edited form (source) | Substitution that returns the unedited row | Carry condition |
|---|---|---|---|---|
| (104) inner consistency | L0 | unchanged, root t̂ has no offset (R1) | none | the root digits are the paper's |
| (104′) | L1 | Σ c^A_i (G t̂_i − u^t_i) = A G ẑ (E3) | G t̂_i = t_i + u^t_i (mod q) | Lemma 3.3(a) |
| (104″) | L2 to L5 | Σ c^A_i (G t̂_i − u^t_i) = A (G_{b_z}ŷ − o) (E3) | as above, and G_{b_z}ŷ − o = z over Z | Lemma 3.3(a), (c) |
| (102′) packing fold evaluation | L0, L1 | Σ c_i (Ĝ ê_i − Pack(u^e_i)) = L(G ẑ) | Ĝ ê_i = Pack(e_i + u^e_i), Pack is Z_q-linear | Lemma 3.3(a), (c) |
| (103″) trace fold evaluation | L2 to L5 | Σ c_i (G ê_i − u^e_i) = aᵀ (G_{b_z}ŷ − o) | G ê_i = e_i + u^e_i (mod q), G_{b_z}ŷ − o = z | Lemma 3.3(a), (c) |
| (105′) outer | L1 to L3 (compressed C_W) | B x_σ − G_{−2} û_{1,σ} = −u_{F1,σ} | û_1 = G^{−1}_{−2}(B x + u_F1) | Lemma 3.3(b) |
| (105) outer | L0 (root), L4, L5 (raw payload) | unchanged | the payload is B x | none |
| (106′) opening | L0 to L3 (compressed D) | D ê − G_{−2} v̂_1 = −u_H1 | v̂_1 = G^{−1}_{−2}(D ê + u_H1) | Lemma 3.3(b) |
| (106) opening | L4, L5 (raw payload) | unchanged | the payload is D ê | none |
| (47′) compression | L0 (H), L1 to L3 (F and H) | K_1 ξ_1 − G_{−2} ξ_2 = −u^(2) | ξ_2 = G^{−1}_{−2}(K_1 ξ_1 + u^(2)) | Lemma 3.3(b) |
| last relation of (47) | where compressed | K_2 ξ_2 = p, unchanged (paper line 2232; (48) is the depth-0 row M x̂ = p, which C1 does not use) | p is computed as K_2 ξ_2 | none |
| (100′) packing scalar row | L0, L1 | target v_root + Σ ω^(100) u^e | Σ_l b_l ê_{…,l,…} = e + u^e (mod q) | Lemma 3.3(a) |
| (101′) trace scalar row | L2 to L5 | target v̄_root + Σ ϑ θ ω_Tr(u^e) | as above | Lemma 3.3(a) |

The edit changes the witness values and the public targets. It changes no row's left side and no identity that Lemma 10.7 relies on. □

**Machine-checked [Lean, `Accept.lean`].** Over any commutative ring and arbitrary matrices A, G, G_z: rows (104′) and (104″), (103″), (105′), (106′) and (47′), (100′) and (101′); the edited row holds if and only if the unedited row holds for G t̂ − u and G_z ŷ − o; and plane-0 subtraction removes g_0·o exactly once for any gadget row. The identities named in Lemma 10.7, and that the code computes these rows, are not in Lean.

### 3.5 Ring reduction at α [proved here, relative to Lemma 7.1(1), Lemma 7.3 and Theorem 7.4(1)]

**Lemma 3.5.** For every α and every τ_1:
- (a) **Lift route (L0, L1).** The lifted rows hold over Z_q[X] with the honest quotients of the unmodified protocol. The offset targets enter unreduced, as c_i(α)·u_i(α).
- (b) **Quotient-free route (L2 to L5).** Σ_x [m_τ(x)(w(x) − ū(x)) + m_tr(x) w(x)] = V^Q, where m_τ and m_tr are the two weights of (125′) (Section 2.2), with m_τ + m_tr the paper's full weight m_τ1 of (125), V^Q is variant Q's batched target with reduced offset terms and ū is the plane-0 response offset of (125′). Equivalently Σ_x m_τ1(x)(w(x) − ū(x)) = V^Q, because Σ_x m_tr(x) ū(x) = 0.

*Proof.*
- (a) As polynomials of degree below d over Z_q, [G t̂_i](X) − u^t_i(X) = t_i(X), and likewise for ê and the chain images. So every unreduced product equals the unmodified one, and the unmodified quotient satisfies the lifted row (soundness.md 1.3, proved there). Lemma 7.1(1) then gives (116) for every α. The lifted residual has degree below 2d_max, the paper's bound (referee-soundness W2; soundness-final.md P4 and 8, W2).
- (b) By Lemma 7.3, ((f·g) mod X^d + 1)(α) = Σ_k g_k κ_{f,α}(k). Batching the rows of Lemma 3.4 with τ_1 gives Σ_x m_τ1(x) w(x) + Σ_r τ_r (A o)_r(α) + τ_fold (aᵀ o)(α) = V^Q, with every product reduced, where m_τ1 = m_τ + m_tr is the full weight. Theorem 7.4(1) (lines 3551 to 3554) is the unedited form of this step. Its hypotheses hold. The outgoing witness, the address maps, the public multipliers and the targets are fixed before α. Every offset a level-h row reads is keyed at E_h, F_{h−1} or F_h, and each key is a prefix of the stage input of c_h, which precedes α (R6; soundness-final.md P3(a)). Now the response enters only rows 1 and 2 of Figure 5 (U3, lines 3311 to 3334, verified in referee-soundness item 10 and soundness-final.md P4), and plane 0 carries weight b^0 = 1. So m_τ1(π(u,0)) = −Σ_r τ_r κ_{A_{r,j},α}(k) − τ_fold κ_{a_j,α}(k) for u = (j, k). The trace weight m_tr belongs to the scalar row and is supported on the ê segment only (Section 2.2), so m_tr(π(u,0)) = 0: the displayed value is m_τ(π(u,0)), carried by the fold-evaluation (consistency) row and the A rows, both inside m_τ. ū is supported on the plane-0 response cells, so Σ_x m_tr(x) ū(x) = 0 and Σ_x m_τ(x) ū(x) = Σ_x m_τ1(x) ū(x) = −Σ_r τ_r (A o)_r(α) − τ_fold (aᵀ o)(α). Subtracting gives Σ_x m_τ1(x)(w(x) − ū(x)) = V^Q, and with Σ_x m_tr(x) ū(x) = 0 this is the claim. □

**Check [sampled].** The identity of (b) holds in 20 of 20 random toy instances with reduced kernels and fails in 20 of 20 with the unreduced A(α)o(α). A verifier with the unreduced target rejects 20 of 20 honest proofs (`accept_toy.log`). This is the A8 hazard. The algebra of (b) is machine-checked for the full weight m_τ1, without the split into m_τ and m_tr [Lean, `Accept.lean`]; the split adds only Σ_x m_tr(x) ū(x) = 0, which is not in Lean, and the toy has no scalar row, so m_tr = 0 there. Lemma 7.3 and Theorem 7.4(1) are cited.

### 3.6 Range check and binariness [proved here]

**Lemma 3.6.** Every Boolean entry of w^(h+1) lies in A_{b⋆}. Every compression digit lies in {−1, 0}. So every product-tree sum-check of (80) has a true claim, Σ_x eq̃_Ibin(r_v, x) w(x)(w(x) + 1) = 0, and s_claim = s̃(r_v).

*Proof.* By Lemma 3.3 the response digits are in A_{b_z}, the field digits in A_{b_open} and the compression digits in {−1, 0}. The quotient digits of L0 and L1 are the paper's, because the quotients are unchanged (Lemma 3.5(a)). Padding is 0. The schedule's b⋆ is chosen so that A_{b⋆} contains every digit alphabet of the witness (lines 2865 to 2871). In C1, b_z = b_open at every level (Section 2.5). So every Boolean entry lies in A_{b⋆}. Then Q_{b⋆}(w(x)) = Q_sq(s(x)) = 0 at every Boolean x (line 2904). Each product-level relation of the tree holds pointwise, so each batched claim is true. The leaf claim s̃(r_v) is the definition (line 2925). The binary sum vanishes because w(x)(w(x) + 1) = 0 on I_bin and eq̃_Ibin vanishes off I_bin. Lemma 3.1 finishes each sum-check. F′ changes only which digits are committed. They stay in the alphabet. □

The verifier tests nothing about y beyond (80) (soundness-final.md E2 and E3). The interval test on y is prover-side admission (A3).

### 3.7 Shifted norm check at L4 and L5 [proved here, relative to Lemma 6.4 and Proposition 6.5]

**Lemma 3.7.** Under convention N, the honest prover passes the E_resp decoding, R7, (88′), the fused leaf (90′), and the binding (92).

*Proof.*
1. **Decoding.** By Lemma 3.3(f), E_resp = ‖z_h‖² ∈ [0, S_max], and its canonical encoding at the width of S_max exists (lines 3031 to 3033).
2. **R7 and the lift.** By Lemma 3.3(e), each claim passes R7 and lifts to its integer value. This is Lemma 6.4′ of soundness-final.md 6.2, step 4. The paper's proof uses only that each limb is an integer bounded by its B and that (87′) holds. Both hold for z′_0 with B′_0 = 63.
3. **Reconstruction.** Σ_a b^a z′_a(u) = y_u − o_u = z_u over Z, by Lemma 3.3(c). Expanding Σ_u z_u² by bilinearity gives the right side of (88′). So the reconstruction equals ‖z_h‖² = E_resp. It is nonnegative and at most S_max. This is Proposition 6.5′.
4. **Fused leaf.** On the Boolean cube, z′_0 = z_0 − o. MLEs are linear, so z̃′_0 = z̃_0 − õ. The Boolean sum of P′_norm is C′_norm by the definition of p′, and the range part sums to C_rng by Lemma 3.6. Lemma 3.1 makes every round pass. The verifier's final value uses ẑ_0 − õ(r_v) = z̃′_0(r_v), ẑ_1 = z̃′_1(r_v), the public 1̃_{I_t}(r_v) and the leaf value at s_claim. These equal the polynomial's value at r_v. The degree per variable is 3, as in the paper, so the message format is unchanged.
5. **Binding.** ẑ_a = z̃_a(r_v) = Σ_x eq̃(r_v, x) z_a(x) = Σ_{u∈[N_A]} eq̃(r_v, u) w(π(u, a)), which is (92). □

**Check [sampled].** The unshifted per-claim bound block·(b/2)² rejects 2 of 20 honest toy proofs. A leaf that omits õ rejects 20 of 20. A verifier that forgets o rejects 20 of 20 (`accept_toy.log`). At C1, honest p′_{t,0,0} can reach 16,257,024 against the code's bound 4,194,304 (`final.log` part B), so R7 is required.

**Machine-checked [Lean, `Accept.lean`].** (88) for any plane count, partition and ring; with k·o on plane 0 it equals Σ_u ((Gŷ)_u − k·o_u)²; the honest case gives ‖z‖²; the leaf evaluates z_0 − o; the binding (92). Lemma 6.4 and Proposition 6.5 of the paper are cited.

**In real code [run, s01 and s02].** The shifted norm check ran at L4 and L5 of 30-variable proofs with the per-claim bound 4,096·B′_a·B′_{a′}, B′_0 = 63. A verifier with k = 0 at the leaf rejects the honest proof at L4.

### 3.8 Fused relation sum-check (125) merged with (93) [proved here]

**Lemma 3.8.** At L2 to L5 under realization (b), and at L0 and L1 on the lift route, the Stage 2 sum-check passes, including its final check with m_{τ1}(r_2) = m_local(r_2) + σ_S, and v_W = w̃^(h+1)(r_2).

*Proof.* The claim is V^Q + C_bind + γ·s_claim (C_bind only at L4 and L5). The true sum of g in (125′) is the sum of four parts.
- Σ_x [m_τ(x)(w(x) − ū(x)) + m_tr(x) w(x)] = V^Q, by Lemma 3.5(b). The scalar-row weight m_tr multiplies w unshifted, as in (125′); it is supported on opening digits, where ū = 0.
- Σ_x m_bind(x) w(x) = C_bind, by (92) and Lemma 3.7.
- γ·Σ_x eq̃(r_v, x) w(x)(w(x) + 1) = γ·s_claim, by Lemma 3.6.
- ζ_bin·Σ_x eq̃_Ibin(r_v, x) w(x)(w(x) + 1) = 0, by Lemma 3.6.

So the claimed sum is the true sum, and Lemma 3.1 makes every round pass. γ multiplies only the eq̃(r_v, ·) term and ζ_bin stands alone, as in the paper's (125) (lines 3597 to 3606) and in the verifier's Stage 2 oracle. There γ (`batching_coeff`) multiplies eq̃·w(w + 1) only, while the ζ_bin·eq̃_Ibin·w(w + 1) term enters through the compression oracle without γ (akita-verifier `src/stages/stage2.rs:309-310, 334-342, 488-491`; `code_facts.log` part 4). The last-round value of Section 2.2 uses the same coefficients, so the prover's polynomial and the verifier's final value agree. With γ on both terms, as an earlier version of this note wrote, the prover's final value would carry γζ_bin where the verifier computes ζ_bin, and the two differ whenever γ ≠ 1, ζ_bin ≠ 0 and v_W(v_W + 1)·eq̃_Ibin(r_v, r_2) ≠ 0: the difference is exactly (γ − 1)·ζ_bin·eq̃_Ibin(r_v, r_2)·v_W(v_W + 1) [Lean, `misplaced_gamma` and `misplaced_gamma_ne` in `Accept.lean`]. At the end the verifier computes m_τ(r_2) and m_tr(r_2), whose sum is the paper's m_τ1(r_2), by the setup scan (126) and (132), since C1 has no offloaded edge. It computes ũ(r_2) in N_A multiply-accumulates, because ū is supported on the plane-0 sub-cube, and it computes m̃_bind(r_2), eq̃(r_v, r_2) and eq̃_Ibin(r_v, r_2) (Appendix C.2). The prover sends the true v_W. So the final check holds. The degree per variable is 3, unchanged, and σ_S and Stage 3 are unchanged (soundness-fprime.md 1.1). On the lift route there is no ū and no response offset. The same parts hold with the lifted rows of Lemma 3.5(a), without C_bind. □

**Machine-checked [Lean, `Accept.lean`].** Σ g = V^Q + C_bind + γ·s_claim with coefficient (γ·eq̃ + ζ_bin·eq̃_Ibin), with and without the binding, and that the binary sum vanishes on honest cells. The Lean statement has one relation weight, the full m_τ1, shifted as a whole; the split of (125′) into m_τ and m_tr is not in Lean. Lemma 3.1 and the code's oracle are not in Lean. That `batching_coeff` is γ and `binary_batching` is ζ_bin is read from the names, not traced to the challenge sites (s13).

### 3.9 Tensor reduction, boundary opening and terminal [proved here]

**Lemma 3.9.**
- (a) **Tensor reduction.** At each evaluation-trace receiver (folds 2 to 5 and T), the column-partial check, the sum-check (54), the check θ_g ≠ 0 of the paper's verifier and the final value pass.
- (b) **Boundary opening.** After fold h < 5 the parties hold a true claim w̃^(h+1)(r_2) = v_W on C_{W,h+1}. After fold 5 the terminal holds the true inner state t_i = A_term s_i (with δ_t = H_dig(t_{B−1}), the terminal digest oracle of Lemma 10.47) and the true claim on w^(6).
- (c) **Terminal.** The decoder accepts the payload, the cap check passes, the recomputed t_{B−1} and e_{B−1} hash to δ_t and δ_e, and (128), (129) and (130) hold.

*Proof.*
- (a) The incoming claim is true by (b) at the previous fold. The partials and the final products are the true values, so each check is an identity (Theorem 5.1 and Lemma 10.7), and Lemma 3.1 covers (54). The paper's verifier rejects a zero factor (line 2479; Figure 4 step 0, line 2794), and F′ inherits that check. θ_g ≠ 0 holds because the completed phase had no tensor-factor event: P_256 restarts on one. The verifier of the code at 999b59f0 makes no such check and accepts with or without the restart (Section 6.3).
- (b) v_W is the true evaluation (Lemma 3.8). At fold 5 the prover sends the true t_i.
- (c) By (T1), every coordinate fits i16 and the payload is within 24,576 bytes. The honest encoding is the canonical one that the decoder accepts (`tail_segments.rs:191-223`). By (T2), the cap check (`terminal/direct.rs:305-309`) passes. By Lemma 3.3(g), z_T is its own centered representative. (128) is Σ_i c_i t_i = Σ_i c_i A_term s_i = A_term z. (129) is Σ_i c_i e_i = a_termᵀ G z, by the same linearity. (130) holds because e_i are the true partials of the true reduced claim. In (131), every accepted fold challenge is a unit (line 3782), so the recomputed blocks are the true t_{B−1} and e_{B−1}, and they hash to the digests the prover sent. T has no offset of either kind, so the edit touches none of these identities. It changes only the values of the cells of w^(6) that the terminal opens. □

### 3.10 The acceptance theorem

**Theorem 3.10 (acceptance) [proved here, given L, K and the cited paper results].** Take C1, F′ as specified by soundness-final.md Sections 1 and 2 (whose R7 is convention N), and P_256 with P1 to P3. For every choice of the oracle tables H_FS, H_setup, H_dig, H_side and H_off, and every admitted request, if P_256 outputs π then the verifier of F′ accepts π.

*Proof.* The verifier's checks, in order, and the lemma that passes each one. The list of checks is read from the paper's Figures 4 and 5, its Section 8.2 and the list in the proof of Lemma 10.7, with the edits of soundness-final.md E3 to E5. It is a reading of the specification, not of a running verifier.

| Check | Where | Passes by |
|---|---|---|
| schedule digest, PROTOCOL_VERSION 9 and statement | first message | R4 and R10; both sides use one schedule, one profile (50, 2^64) and one version. R11 holds for the standalone session identifier (s09 [run]) |
| offset recomputation | every site | V derives every offset from its own d at the E1 keys and reads none from π (R2); the values equal P's (Lemma 3.2) |
| tensor reduction: column partials, (54), θ_g ≠ 0, final value | folds 2 to 5, T | Lemma 3.9(a). The θ_g ≠ 0 test is the paper's; the code at 999b59f0 has none (Section 6.3) |
| setup-product check | none at C1 | the schedule has no offloaded edge |
| payload shapes (C_W, v_pub, partials) | every fold | the honest payload has the scheduled shape |
| attempt nonce width | every fold and T | the nonce is below 256 at L0 and below 4,096 elsewhere; both fit the 12 bits that the verifier accepts at every stage (K4, `final.log` part C; D9) |
| proof of work | every fold, T and the 498 once-only sites | the honest counter is the first passing one below 2^(g+7), and V checks the same predicate on the same state (K3, Lemma 3.2). V absorbs the counter it reads into d, as the preview did (E0, P2). A logged run has 505 = 498 + 7 searches per transcript (s05, s12) |
| fold-challenge sampler | every fold and T | (A2) on the kept attempt, read on the same state |
| field challenge pools | every challenge | the phase had no pool failure; V decodes the same bytes (K1, Lemma 3.2) |
| ring rows at α, and the scalar row | every fold | Lemmas 3.4 and 3.5 |
| range product tree (80), binariness | every fold | Lemma 3.6 |
| E_resp decoding, R7, (88′), fused leaf (90′) | L4, L5 | Lemma 3.7 |
| Stage 2 sum-check (125) with (93′), m_{τ1}(r_2), v_W | every fold | Lemma 3.8 |
| boundary claim | every fold | Lemma 3.9(b) |
| terminal decoding, cap, (131) digests, (128) to (130) | T | Lemma 3.9(c) |
| plan completion and end of string | end | the honest proof consumes the plan exactly (K2, P3) |

Lemma 3.2 makes every value that V recomputes equal to P's, so each listed lemma applies to V's own computation. □

**What the theorem does not need.** It needs no probability statement and no model. It holds for every oracle table, including tables with digest collisions and with Z_q fallbacks, because no check reads whether an offset is uniform or fresh. The probability enters only through the abort bound (Section 8). For the same reason it holds for requests chosen with oracle access (Section 8.2).

**What the theorem is.** It is a statement about a run of the written specification, relative to the honest identities of the paper's Lemma 10.7 and to K and L. It is not formalisable as written: only its algebraic row lemmas are in Lean (the blocks above), and Lemmas 3.1, 3.2 and 3.9 are not (s16). It says nothing about running code. The full F′ has never run. What ran in real code is listed in Section 9.

**Toy check [sampled, `completeness-final/accept_toy.py`, `accept_toy.log`].** One F′ fold over Z_P[X]/(X^8 + 1) with P = 2^31 − 1 runs the protocol of this section end to end. It has response base 8 with 2 digits, offsets in [−4, 3], an A row block, a fold row, one negative-binary D path with its final row, the range leaf of degree 5 fused with the shifted norm claims, and the Stage 2 sum-check under (125′). Fiat-Shamir is a SHA-256 chain. The offsets follow E0 and E1. They use a SHA3-256 side digest of the absorbed messages only, SHAKE256 streams under a separate tag with site tags and chunk indices (16-coordinate chunks, so the derivation crosses chunks), the byte window sampler and the capped Z_q sampler. Each attempt runs on a detached preview that absorbs the attempt nonce and a 3-bit proof of work. The results are as follows.
- Conventions N and S accept 20 of 20 honest proofs.
- Realization (a) with the reduced target accepts 20 of 20 honest proofs.
- The Z_q sampler's word rejection rate is about 1/2 at P = 2^31 − 1, so the 8-word fallback fires. 4 of the 20 honest proofs used it, and all 4 were accepted.
- Every negative control is rejected in every run. The controls are the two G3 mixtures, the leaf without õ, the forgotten offset, the unreduced target, the dropped carry, a flipped t̂ digit, the prover that absorbs rejected nonces, the commit that installs the sponge without d, and the digest that absorbs every tried counter.
- The unshifted per-claim bound rejects 2 of 20 honest proofs.

The toy checks that the equations of this section are typed consistently. It proves nothing about C1.

**What the toy does not cover (s20 B7).** It has the objects t, e, H1 and resp only. It has no F1, F2 or H2 object, so no (105′) and no (47′); no scalar row (100′) or (101′); no lift route, so no (102′), (104′) or unreduced targets; no L2 window; no root loop and no restart. Its tags are `toy/offset-digest/v9` and `toy/offset-xof/v9`, its chunk is 16, its messages are not word-aligned, and it has no schedule digest and no version.

## 4. Premise L in full (Task 3)

Each fact is read from code at 999b59f0. "Support" lists the independent checks. None of them is a proof. The dumps come from the un-offset prover, so they confirm layout and not offset semantics (referee-v2-b Section 3).

**Measurement (s11) [run].** A swarm worker instrumented the unedited prover and verifier and dumped 19 real 30-variable fp32 dense transcripts: one random input, one structured input (every base-128 digit 0 or −64), random seeds 2 to 17, and one run with a hook that discards attempts the prover had admitted. All 19 proofs verify, and 1,961 checks have 0 failures. Each premise was given a falsifying observable, with controls that fail (unpacked cells, reversed rows, digit-major order). The table cites this as "s11". Its limits:
- The schedule is the published row, not C1: the unpatched revision loads the L5 cap 1,457,283,367. The cap is read only at admission, but no C1 run was made.
- The prover is the unedited one. The keys E_h, T_h and F_h, and "no un-offset digits", are objects of F′ and were not observable.
- Independence under M and the cited mask laws are model statements and were not observable. The sign statistics do not contradict fairness (pooled z-scores between −1.76 and +0.87 by level; the largest of 126 per-transcript scores is −3.87 at L5, which has chance 1.4% under fair signs).
- No natural retry occurred in 18 runs, so retry evidence comes from the hook.
- ϑ is never drawn at this configuration, and the z_linf_cap is not set at T, so those branches were not observable.

| # | Fact | Code | Used by | Support |
|---|---|---|---|---|
| L1 | **Fold kernel.** z_h[p] = Σ_{r<R_h} c_r·S_h[r·P_h + p] in R_q, rows = blocks, over the committed (packed) cells. (R_h, P_h) = (30, 1024), (12, 512), (8, 256), (7, 128), (5, 128) at L2, L3, L4, L5, T | cpu-backend `sources/poly_helpers/decompose_fold_partitioned.rs:412` (`element_partitioned_decompose_fold`); committed reads `witness.committed.unwrap_or(&witness.logical)` at `opaque/recursive/witness/recursive_kernels.rs:38, 71, 128` and `opaque/recursive/commit.rs:115-154` | every energy and range bound (V2 Sections 5 to 7, HR Sections 3 and 4), Lemma 3.3(d) | hr.md 2 (reading); referee-v2-a item 8 (reading of the fold file); referee-v2-b `layout_recover.log`: exact integer identity at every position on 6 dumps × 4 stages, masks ±1 of weight 31, both controls fail; s11: 0 mismatches of 131,072, 65,536, 32,768, 16,384 and 16,384 response coefficients at L2 to T, with (R, P) as stated; both controls fail [run] |
| L2 | **Packing map.** Committed cell = pack(logical) by `pack_tensor_base_lift_i8_digits`: 32 single coordinates at [0,16) ∪ [64,80) with ω = 1, and 48 pairs (x, x′) with x ∈ [16,64), x′ ∈ {x+96, x+64, x+32}, holding (a + b, b − a) with ω = 2. P Pᵀ is diagonal and Pᵀ P = diag(w), w_j = 1 if j ≡ 0 (mod 4) and 2 otherwise | types `field_reduction.rs:300-460`, function at line 362 | E(S) = Σ w d² (V2 2.4), the row laws of HR Lemma 3.2, Lemma 3.3(d) | completeness.md 2.4 and hr.md 2 (reading); referee-v2-a `independent.log` (own port); referee-v2-b `checks.log` (own matrix) and recovery succeeds only with committed = PK·logical; hr.md `dumpcheck`: committed = pack(logical) on 5,904, 1,972, 896 and 634 cells; s11: one fixed integer 128×128 matrix reproduces every cell on 30,536, 5,904, 1,972, 896 and 634 cells, with the stated rows and weights [run] |
| L3 | **Overlap constant.** A_j = Σ_k w_k ω_{k−j} = 392 for all 128 shifts j | consequence of L2 | V2 Lemma 5.4, exact mean D = 31·392·(85/4)·4,688 | `v2.log`; referee-v2-a `independent.log`; referee-v2-b `checks.log`; s11: A_j = 392 for all 128 shifts from the fitted matrix [exact] |
| L4 | **Response planes.** Response ring element n is stored as δ_f consecutive cells, cell n·δ_f + d holding digit d (low digit first), aligned by coefficient; in the witness index z_start + row·δ·128 + a·128 + coeff | cpu-backend `opaque/fold.rs:196` (`emit_z_planes`, lines 228-266), `opaque/witness_build/finalize.rs:769-790`; params `witness.rs:317-358`; `relation_range_image.rs:185-190, 238-246` | the map π of (81), the S_3 digit pattern, the S_5 even and odd split, Lemma 3.3(c) | hr.md 2, soundness-fprime.md 5.8 (reading); referee-v2-b: the recovery uses this map and any other map breaks the exact identity; s11: 0 digit mismatches at S_1 to S_T, final carry 0; the digit-major control mismatches 84% to 96% [run]. Under F′ the layout is unchanged and the content is the digits of y = z + o |
| L5 | **Field planes.** Each field ring element occupies δ_open consecutive cells, digit l at cell f·δ_open + l of the field region; all digits of one Z_q coefficient share its coefficient index; index ((sem·S + sub)·δ + digit)·D_role + coeff with S = 1 at L2 to L5 | types `proof/witness_emission.rs:37` (`emit_witness_e_planes`); params `witness.rs:1053-1107` | S_3 rows 6 to 10 ("digit e mod 8"), S_5 rows 4 to 6 (digit parity), field-cell laws | hr.md 2, soundness-fprime.md 5.8 (reading); referee-v2-b `cellkinds.log`; s11: witness ranges equal the digit streams at every level, 0 mismatches in an own decomposition [run] |
| L6 | **Field decomposition window.** x̃ = x if x ≤ T else x − q, T = min(T_δ, ⌊q/2⌋), then δ = ⌈log_b q⌉ balanced digits | algebra `ring/cyclotomic/decomposition.rs:16-32`; `budget.field_range` (budget.py lines 190 to 195) | field-digit laws (`budget.field_stats`), Lemma 3.3(a) | `final.log` part A: code threshold = paper threshold (line 1403) for bases 8, 16, 32, 64 and 2; s11: recomposed = x if and only if x ≤ T for every dumped value; base 16 uses T_δ = 2,004,318,071 and bases 32 and 64 use ⌊q/2⌋ [run] |
| L7 | **S_3 layout** (12 × 512, cell 512r + e). Response [0, 3072): rows 0 to 5, digit (2r + e) mod 3 of y_2 element ⌊(512r + e)/3⌋. Field [3072, 5712): rows 6 to 10 at digit e mod 8, and row 11 for e < 80. Binary [5712, 5904): row 11 for 80 ≤ e < 272. Zero [5904, 6144) | L4, L5 and L13 | HR π_3 (Section 3), V2 Lemma 5.4 Steps 4 and 5 | referee-v2-b `cellkinds.log` on 4 dumps; hr.md `dumpcheck` (cells 0 to 59); s11: boundaries and both index formulas, 0 mismatches [run] |
| L8 | **S_4 layout** (8 × 256). Response [0, 1024), cell 2n + d holding digit d of y_3 element n. Field [1024, 1780), 108 elements × 7 digits. Binary [1780, 1972). Zero [1972, 2048) | L4, L5 and L13 | the encoding charge ε(E\*_4), μ_F and the S_4 field-cell energy of V2 Lemma 5.4 | referee-v2-b `cellkinds.log`; s11 [run] |
| L9 | **S_5 layout** (7 × 128). Response [0, 512): even p, rows 0 to 3, low digits of y_4; odd p, rows 0 to 3, top digits of element m = 64r + (p − 1)/2. Field [512, 896): rows 4 to 6, digits {0, 2, 4} at even p and {1, 3, 5} at odd p | L4, L5 and L13 | HR Lemmas 4.1 and 4.2 (even and odd), V2 7.4 | referee-v2-b `cellkinds.log`; hr.md 2; s11: even and odd response formula and field digit parity, 0 mismatches [run] |
| L10 | **S_T layout** (5 × 128). Response [0, 256), field [256, 634), zero [634, 640) | L4, L5 and L13 | V2 7.6 and 7.7, completeness.md Lemma 7.8 | referee-v2-b `cellkinds.log`; s11 [run] |
| L11 | **Row masks.** Within one attempt the R_h masks of a group are decoded from disjoint K-bit ranges of one squeezed message. At L0 to L3 mask c reads bits [cK, (c+1)K). At L4, L5 and T mask c is the c-th accepted candidate of a pool of 172, 165 and 151 candidates, K = 130, read in order. So the masks are independent under M, given that the pool does not run out (A2). At L1 to T each mask has exactly 31 nonzero entries, all ±1 (planner `chal=pm1:31,pm2:0`). At L0 it has 31 entries ±1 and 10 entries ±2 (`chal=pm1:31,pm2:10`), and ρ_0 is cited for that law. The laws are cited: colex of the first 2^98 ranks (2^87 at L0) with fair independent signs at L0 to L3; uniform on the acceptance set, with G_h, g_k and (31/128)·Id at L4, L5 and T | verifier `fold/challenges.rs:13-41`; types `proof/fold_challenges.rs:41-82`; transcript `proof_stream.rs:45-50` | the Markov identity E‖z‖² = 31·E(S) (completeness.md 2.3), every mask-law step | `range.md` H1 and H2, `orbit.md` (cited); referee-v2-b `masks_opnorm.log` (L4, L5 operator norms ≤ 12.97 < 13) and `masks_colex.log` (L2, L3 ranks below 2^98); s11: weights exactly as stated; an own decoder reproduces every mask; K = 128 at L0, 129 at L1 to L3, 130 at L4 to T; used masks have operator norm ≤ 12.9992 and skipped in-range candidates ≥ 13.0163 [run]. Independence under M and the cited laws: not observable |
| L12 | **Order of messages and draws.** Within level h the order is ṽ (L2 to L5), v_pub^(h), ϑ (at C1 each level has one claim, the weight is the constant one and nothing is drawn), and then the attempts. Within an attempt it is the nonce, the proof of work, one challenge message per group with nothing absorbed in between, and then C_{W,h+1} (K4). So E_h and T_h = F_{h−1} of soundness-final.md E1 precede every attempt of fold h, and F_h closes each attempt's prefix before c_h | prover `protocol/ring_relation.rs:225-345` then `fold_grind::sample_multi_group_fold_decompose_witnesses`; verifier `fold/challenges.rs:24-38`, `fold/mod.rs:110-119, 275-282`, `transcript_grinding/replay.rs:570-600`; K4 locations | V2 Lemma 5.2 (freshness), R6, Lemma 5.3′ (Φ precedes the attempts), Lemma 3.2 | referee-v2-a item 3 (reading); soundness-final.md E1 and P3(a) (reading); s11: per level the logged records are the opening-reduction atoms (levels 2 to 6 only), the fold binding, the opening payload, the fold nonce, the proof-of-work nonce and check, one fold-challenge squeeze of exactly the decoded length, and the next witness, with nothing absorbed between nonce and challenge [run]. ϑ and the keys E_h, T_h, F_h: not observable. Under F′ the order holds only if the implementation adds no absorb |
| L13 | **Witness compositions.** S_3: 393,216 response digits, 337,920 field digits, 24,576 binary digits. S_4: 131,072, 96,768, 24,576. S_5: 65,536, 49,152, 0. S_T: 32,768, 48,384, 0. No un-offset non-response digits from S_3 on | soundness.md 1.5 and `cost.log`; `l5.md` Section 2 | L7 to L10, every energy mean | completeness.md 2.4 table (cited); referee-v2-b `cellkinds.log` (cell counts); s11: the range lengths as stated [run]; "no un-offset digits" not observable |
| L14 | **Terminal encoding.** The decoder refuses a payload over z_payload_bytes = 24,576, values beyond the z_linf_cap (not set at T in this schedule) or i16, and noncanonical padding; the cap check reads the decoded values; the prover's admission probe tests the same bounds; the Rice cost per coordinate is cited from `l5.md` | types `proof/tail_segments.rs:191-223`; verifier `terminal/direct.rs:305-309`; prover `protocol/fold_grind.rs:100-135` | Definition A (T1, T2), completeness.md Lemma 7.8, V2 7.7, Lemma 3.9(c) | s11: the real 20,691-byte payload decodes to the prover's z_T; the decoder refuses a trailing zero byte, a payload one byte short, a budget one byte too small, a nonzero padding bit and an oversized payload; prover and verifier hold the same layout and cap [run]. The z_linf_cap branch: not observable. The Rice formula stays cited; the real cost was 10.10 bits per coordinate |
| L15 | **L0 carry layout.** z_0[p] = Σ_{r<1,024} c_r·ŝ_r[p] in R_q with d_A = 2,048 and one challenge per block, over 1,024 blocks of 512 positions. The cells ŝ are the balanced base-2^7 digits (5 per coefficient) of the root polynomial, so each lies in [−64, 63] and has magnitude at most 64 (the top digit lies in [−8, 8]). The response has A_width·d_A = 2,560·2,048 = 5,242,880 integer coordinates. Each mask has 31 entries ±1 and 10 entries ±2, so its squared weight is 31 + 4·10 = 71. The subring embedding moves positions by a stride and keeps the values. So each coordinate is a signed sum over at most 1,024·41 terms whose squared weights sum to at most 1,024·71·64² | plan row L0 (`blocks=1024`, `positions=512`, `inner=base2^7x5`, `chal=pm1:31,pm2:10`, `A_width=2560`, `d_a=2048`, `interval=[-149796,112347]`, `src=CanonicalCoefficientTable`, `A_route=Linf`); root fold cpu-backend `sources/dense/ops.rs:35-95`, where the fixed-NTT path (45-61) needs 4 digits of base 2^16 (`dense/fixed_fold_ntt.rs:17-18`), so C1 takes the balanced paths (67-89; cached planes from `dense/poly.rs:475-528`); kernel `sources/poly_helpers/decompose_fold_partitioned.rs:412-460`; digit map algebra `ring/cyclotomic/decomposition.rs:44-47`; embedding challenges `challenges.rs:461-535` | ρ_0 (`carry/argument.md` line 37) | `fixes-final/code_facts.log` part 2 checks each cited line and the plan fields, and recomputes ρ_0 ≤ 3.279282523·10^-3 from them; s11: z_0 recomputed from the caller's table with no prover code, 0 mismatches of 5,242,880 in all 19 runs; 1,024 masks of squared weight 71; ρ_0 recomputed from the dumped quantities is 3.279282522560·10^-3 [run, exact] |
| L16 | **L1 carry layout.** z_1[p] = Σ_{r<110} c_r·ŝ_r[p] with d_A = 2,048 and 256 positions per block. The source is the canonical (unpacked) coefficient table. A producer packs only for a non-root evaluation-trace receiver with extension degree above 1, and level 1 must use coefficient packing. Each cell is one balanced base-2^3 digit in [−4, 3], of magnitude at most 4. The response has 256·2,048 = 524,288 coordinates. Each mask has 31 entries ±1, squared weight 31 | plan row L1 (`blocks=110`, `positions=256`, `inner=base2^3x1`, `chal=pm1:31,pm2:0`, `A_width=256`, `d_a=2048`, `interval=[-2184,1911]`, `src=CanonicalCoefficientTable`); params `schedule/profiles.rs:37-44`, `schedule.rs:22-24, 757-761`; cpu-backend `opaque/recursive/commit.rs:16-20`, `opaque/recursive/witness/recursive_kernels.rs:38`; digit map as L15 | ρ_1 (`carry/argument.md` line 37) | `code_facts.log` part 2, as for L15: ρ_1 ≤ 1.478524806·10^-9; s11: 0 mismatches of 524,288; all 57,546,368 digits of S_1 in [−4, 3]; no packed S_1 is built; 110 masks of squared weight 31; ρ_1 recomputed is 1.478524806338·10^-9 [run, exact]. Under F′ the field cells of S_1 get offsets but stay 3-bit digits, so the bound 4 is kept |
| L17 | **Fair independent signs at L0 and L1.** Coefficient packing draws its fold challenges from a family with no operator-norm rejection, which is the unrestricted family: every candidate is accepted. A candidate's low w bits, w = 41 at L0 and 31 at L1, are the signs of the nonzero coefficients, and the other bits are the position rank. Under M a candidate is a uniform answer. So the signs are fair and independent of each other, of the ranks, of the other rows' masks (L11) and of the cells, which are fixed before the attempt | params `layout/params/precommitted.rs:529-545` (rejection `None`); challenges `sampler/mod.rs:76-84` (`None` gives `Unrestricted`), `sampler/stream.rs:10-18` | ρ_0, ρ_1 | `code_facts.log` part 2 (citations); referee-v2-b `masks_colex.log` covers ranks at L2 and L3 only; s11: rejection off, candidates = masks = 1,024 and 110, mask c at bits [cK, (c+1)K), in all 19 runs [run]. Fairness and independence are model M: not observable, not contradicted |

L15 to L17 answer referee-final G2. Their inputs are the ones `carry/argument.md` assumed, so ρ_0, ρ_1 and B are unchanged.

L is deterministic. It says where cells sit, what they weigh and in what order draws happen. It contains no probability statement about a witness (referee-v2-a item 8).

## 5. Lemma 5.3′, the first admitted attempt (closes W3)

V2's Lemma 5.3 conditions on a σ-algebra 𝒜 that fixes the field cells of S_{h+1}, but its uses average over those cells (referee-v2-a W3). The missing step is a Fubini exchange. The statement below replaces Lemma 5.3 and its ratio form.

**Setting.** Fix n, a 𝒢-history and a retry stage h ∈ {L4, L5, T}.
- 𝒜_h is the σ-algebra generated by 𝒢 and by the query-and-answer transcript of chain_n up to the stopping time at which S_h is fixed. S_h is 𝒜_h-measurable.
- Φ is the vector of answers that chain_n queries after S_h is fixed and before fold h's first attempt. It contains the T_h offsets (key T_h = F_{h−1}, fold h−1's kept attempt), the E_h offsets (key E_h, after the last absorb before v_pub^(h)), the tensor and opening challenges, and ϑ. Both keys precede fold h's first attempt (L12, soundness-final.md E1). The field cells of S_{h+1} are functions of S_h and Φ.
- ω_k is the vector of answers of attempt k. It holds the attempt's proof-of-work answers, its challenge message and, at L4 and L5, its response offset o^(h), which is keyed at F_h^(k), the prefix after attempt k's nonce and accepted counter. T has no offset (R1).

**Hypotheses** [proved in M\*, from L12 and the E1 keys; Lemma 1.1 moves the conclusions to M].
- (i) Given 𝒜_h ∨ σ(Φ), the ω_1, ..., ω_K are i.i.d. with one law Λ that does not depend on Φ. The H_FS inputs of attempt k are keyed by prefixes that end with attempt k's nonce. Its H_off inputs are (F_h^(k), resp tag of level h, j), whose prefix also ends with that nonce and then the accepted counter. No input queried before the attempts has such a prefix, the nonces differ across k, and the inputs of Φ have shorter prefixes or other site tags. So every input of ω_k is new. A fresh answer is uniform whatever its input, even when the input depends on earlier answers of the same attempt, as F_h^(k) depends on the counter. So the law of each ω_k is a product of uniform laws, decoded by fixed maps (K1, K3, L11, the window sampler), whatever Φ did to the prefix.
- (ii) The admission event adm of Definition A reads only S_h and ω. So p := Λ(adm) is 𝒜_h-measurable and does not depend on Φ.
- (iii) The T_{h+1} answers are keyed at F_h^(k\*) with the t, F1 and F2 tags of level h + 1, and are queried only for the kept attempt, after acceptance (K4). Their inputs differ from the o^(h) input at the same prefix by the object tag, so they are new. They belong to stage h + 1's Φ and never to any ω_k. At h = L5 there are none, because T has no offsets.

**Lemma 5.3′** [proved here]. Let k\* be the first admitted index among K = 4,096 attempts and suppose p > 0. For every measurable f(ω, Φ) ≥ 0, put f̄(ω) := E[f(ω, Φ) | 𝒜_h]. Then

E[f(ω_{k\*}, Φ)·1{k\* exists} | 𝒜_h] = ((1 − (1 − p)^K)/p)·∫ Λ(dω) 1_adm(ω) f̄(ω), and Pr[no admitted attempt | 𝒜_h] = (1 − p)^K ≤ e^{−Kp}.

*Proof.* Condition on 𝒜_h ∨ σ(Φ). By (i) and (ii), V2's Lemma 5.3 applies to g(ω) := f(ω, Φ). It gives the identity Pr[k\* = k, ω_k ∈ ·] = (1 − p)^{k−1}·Λ(1_adm·1{·}), and summing over k gives

E[f(ω_{k\*}, Φ)·1{k\* exists} | 𝒜_h ∨ σ(Φ)] = ((1 − (1 − p)^K)/p)·∫ Λ(dω) 1_adm(ω) f(ω, Φ).

Take E[· | 𝒜_h] of both sides. The factor in front is 𝒜_h-measurable, and so are Λ and 1_adm by (i) and (ii). Since f ≥ 0, Tonelli's theorem exchanges ∫Λ(dω) with E[· | 𝒜_h], which gives the right side with f̄. The exhaustion probability does not involve f. □

**Ratio form** [proved here]. Let A′_h ⊇ adm be the event that the attempt passes every test that does not read o^(h), namely the proof-of-work search, the pool and the cap. Write ω = (m, o), where o is the response offset o^(h). It is keyed after the accepted counter, so it is undefined when the search of the attempt fails; in that case o is taken to be an independent uniform value. Then A′_h reads only m, and o is independent of m, which hypothesis (i) gives. Under Λ given A′_h, o^(h) is still uniform (completeness.md Lemma 6.4). Since (1 − (1 − p)^K)/p ≤ 1/p and f̄ ≥ 0,

E[f(ω_{k\*}, Φ)·1{k\* exists} | 𝒜_h] ≤ (Λ(A′_h)/p)·E_Λ[f̄ | A′_h] ≤ (Λ(A′_h)/p)·sup_{masks} E_{o,Φ}[f | A′_h, S_h, masks].

The last expectation averages over o^(h) and over Φ, which includes the field cells of S_{h+1}. That is exactly what tail_5, even and tail_T compute (V2 7.4 and 7.6). So V2's uses at its lines 304 to 312 and 321 to 324 hold as written, with this lemma in place of V2's Lemma 5.3.

**The odd L5 term without the ratio** [proved here]. Take f = π^odd(S_5). For every admitted ω, the top cells satisfy the cap and legality, and HR Lemma 4.2 bounds the average over the odd field rows (a part of Φ) and over the L5 attempt by odd(cap_L4). So f̄(ω) ≤ odd(cap_L4) on adm, and Lemma 5.3′ gives E[π^odd(selected S_5)·1{k\* exists} | 𝒜_4] ≤ (1 − (1 − p)^K)·odd(cap_L4) ≤ odd(cap_L4). This is V2's line 313.

**Load-bearing condition.** Φ must be queried before the attempts and must not be read by admission. referee-v2-a's toy shows the bound failing when a cell is redrawn per attempt and read by admission (`referee-v2-a/toy_first_admitted.log`, 0.4133 against 1/3), and so does s05's control on 200 random toy laws (68 of 200 exceed the right side). Hypotheses (i) and (ii) exclude that case for C1.

**p > 0.** The identity needs p > 0. The uses in Section 7 have it on the histories they condition on: at C1, p ≥ a_4 − ε(E\*_4) = 0.018644655 at L4, p ≥ p_5min = 0.001885951 at L5 and p ≥ 0.014281 at T (`completeness-v2/v2.log`, C1 block). The ratio form also needs f ≥ 0, which each use has.

**Machine-checked [Lean, `swarm/s15-lean-probability/Chain.lean`], on finite probability spaces.** The identity of Lemma 5.3′ (`E_sel`, `first_admitted`, with `sel_of_first` and `sel_of_none` tying the selection to the first admitted index); Pr[no admitted attempt] = (1 − p)^K ≤ e^{−Kp} (`Pr_exhaust`, `Pr_exhaust_le_exp`); the first inequality of the ratio form (`first_admitted_ratio`); the second under the split ω = (m, o) above (`first_admitted_ratio_bound`, `cond_le_of_forall_masks`); and the odd L5 term (`first_admitted_no_ratio`). Hypotheses (i) to (iii) are hypotheses in Lean: that the oracle model has this product shape is not machine-checked.

## 6. H_F, proof of work and the tensor factor (closes W2)

V2's premise H_F had two parts, a per-message failure bound and a message count. Both are now established from code and the model. Every bound of this section reads only H_FS, which M and M\* share, so it holds in both.

### 6.1 Per-message failure [proved here, from K1 and M]

A field challenge message fails only if more than k of its B candidates are rejected. Under M the candidates are independent and each is rejected with probability ρ ≤ 2^-25. So Pr[fail] ≤ C(B, k + 1)·ρ^{k+1} ≤ (Bρ)^{k+1} ≤ 2^{−(k+1)(R−L)} ≤ 2^-161, because L ≥ log2 B and k satisfies the pool rule. The rule always terminates. The byte cap 2^24 allows at most 2^22 candidates, so R − L ≥ 3. Every honest message has at most 64 elements (K1), so its pool is far within the cap. `final.log` part D checks the exact binomial bound for 13 lengths from 1 to 2^20 and for the largest admissible pool. Given success, the accepted values are exactly uniform (codec comment, `challenge.rs:55-61`).

### 6.2 Message count [read, K2 and K5]

Each field message consumes one plan entry, and a plan has fewer than 2^32 − 1 entries. One transcript consumes one plan, so the messages before the root loop, M_0, and the messages of one root phase after the L0 nonce, M_1, satisfy M_0 + M_1 ≤ 2^32 − 1. P_256 restores the plan cursor with Σ_0 (P1), so every phase is bounded separately. Hence Pr[Pre] ≤ M_0·2^-161. The δ row of B (10^-12) covers 94/q^4 + M_1·2^-161 for every M_1 ≤ 2^121 (`final.log` part E). A logged run has M_1 = 498 field messages per transcript, and their exact failure probabilities sum to 2^-185.495 (s12) [run, exact].

**The value of M_0 at C1.** K5 reads from the plan builder that C1's plan has no entry before fold 0's attempt nonce. So M_0 = 0 and Pr[Pre] = 0. Without K5, K2's limit gives only Pr[Pre] ≤ (2^32 − 1)·2^-161 < 2^-129, which is the u32 plan limit and says nothing about this schedule. The figure M_0 ≤ 2^20 of V2 and completeness.md was never established. K5 replaces it with the stronger M_0 = 0.

### 6.3 The tensor factor: never before the root loop, and what the verifier does [proved here, from the paper; the code facts are read]

A tensor factor θ_g exists only at an evaluation-trace receiver (Figure 4 step 0, "evaluation trace with k > 1 only", line 2786). By (127) those are folds 2 to 5 and T. Every one of them comes after fold 0's attempt nonce. So a zero tensor factor in a run of P_256 always happens inside a root phase, where P_256 restarts. It is charged once per chain inside δ through Theorem 5.1(2), 94/q^4 (cited counts). The pre-root event Pre therefore consists of field pool failures in Y_0 only, and V2's pre-root charge ε_Z = 2^-121.445 is zero. Lemma 4.1 and Corollary 4.3 of V2 hold with this Pre unchanged in form.

**What the verifier does when a factor is zero.** There are two verifiers, and they differ.
- **The paper's verifier rejects** [read]. Section 5.1: "The verifier checks that the sum-check final value equals Σ ζ ṽ and rejects if any θ_g is zero" (lines 2477 to 2479), and Figure 4 step 0: "V checks θ_g ≠ 0 and the final value" (line 2794). The fused scalar row relies on it: both sides of (98) are multiplied by the factor, "which the tensor-reduction verifier has checked to be nonzero" (lines 3233 to 3236). F′ is specified against the paper and inherits the check. Against this verifier the restart is needed, and Lemma 3.9(a) uses it.
- **The code's verifier at 999b59f0 accepts** [read; not run, because the event has probability at most 94/q^4 per chain and no test forces it]. Neither the prover (`akita-prover/src/protocol/prove/opening_reduction.rs:130-153`) nor the verifier (`akita-verifier/src/stages/opening_claims/extension_claim.rs:434-450`) tests the factor. The verifier uses it only as a multiplier: it scales the row coefficients of the scalar row (`stages/opening_claims/mod.rs:64-67`, through `scale_row_coefficients_by_group`, akita-params `src/layout/opening_layout.rs:266`) and the terminal trace (`fold/terminal.rs:164-180`), while the target is the batched final claim Σ ζ ṽ (`extension_claim.rs:419-433`, `opening_claims/mod.rs:68-77`). No inversion and no comparison with zero reads it; a search of the verifier, the prover's protocol code and `akita-types/src/extension_opening_reduction.rs` for zero tests and inversions finds none on this value. For the honest prover every check that reads θ_g is the honest identity multiplied by θ_g: the final claims are ṽ = θ_g·f̄(ρ_g), and the scalar row is (98) times θ_g. With θ_g = 0 both sides are 0 and the checks pass. So against the code's verifier the restart is unnecessary for acceptance.

**Consequence.** Theorem 3.10 holds against both. P_256 keeps the restart, because the specification's verifier is the paper's and rejects a zero factor. The event stays charged in δ, 94/q^4 per chain, as before; dropping it for the code's verifier would only remove that charge, and no bound uses the saving. An implementation of P_256 on the code must add the prover-side zero test itself: it is specification, s04's branch for it compiled and never executed, and s02's prefix aborts on the event instead of restarting. That the code omits a rejection the paper's soundness argument cites is a finding for the author, recorded with the other findings in soundness-final.md.

### 6.4 Proof-of-work exhaustion [proved here, from K3 and M]

A search at target g tries 2^(g+7) distinct counters. Under M each check is a fresh uniform answer, and it passes with probability 2^-g. So a search fails with probability (1 − 2^-g)^{2^{g+7}} ≤ e^{−128}, by 1 − x ≤ e^{−x} (`final.log` part C, every g in 1 to 57). P_256 makes at most 256·(1 + 6·4,096 + 498) = 6,419,200 searches. So ε_pow ≤ 6,419,200·e^-128 ≤ 2^-162.051. The figure 498 is cited (U7) and is also counted from the plan and logged in a run (s12, s13, s04) [run]. The per-search bound, formerly cited from `ledger.md` line 159, is now proved.

Charging each search at its own target from the plan (fold work 10, 6, 4, 3, 3, 3, 3; once-only 16, 288, 180, 1, 7, 4, 2 sites at g = 1, 2, 3, 4, 5, 8, 12) gives 2^-166.054 (`swarm/s12-codec-plan/s12_analysis.log` part E). The stated bound is kept. A proof-of-work failure on a preview aborts the stock prover, as P_256 specifies (s12 [read]).

## 7. Term table for C1 (closes W4)

Each row is the twelve-digit upper bound printed in `completeness-v2/v2.log`. The rows sum exactly to the printed B (`final.log` part E).

| Term | Upper bound | Status |
|---|---:|---|
| ρ_0 | 0.003279282600 | cited argument; inputs L15 and L17; arithmetic recomputed (`code_facts.log` part 2) |
| ρ_1 | 0.000000001500 | cited argument; inputs L16 and L17; arithmetic recomputed (`code_facts.log` part 2) |
| ρ_2 | 0.008561429385 | proved in V2 (cited row bound) |
| π_3 | 0.119194000000 | proved in HR under L |
| T_4in | 0.089525291961 | proved in V2 under L |
| T_4ex | 0.000000000001 | proved in V2 (cited g_8 and ε) |
| T_5in, energy | 0.001466622266 | proved in V2, with Lemma 5.3′ |
| T_5in, range state | 0.229019266418 | proved in V2 and HR under L, with Lemma 5.3′ |
| T_5ex | 0.000441711531 | proved in V2 (cited g_7) |
| T_Tin | 0.000000000001 | proved in V2, with Lemma 5.3′ |
| T_Tex | 0.000000000001 | proved in V2 (cited g_5) |
| δ | 0.000000000001 | proved here, 94/q^4 + M_1·2^-161 with M_1 < 2^32 |
| **B** | **≤ 0.451487605665** | exact sum of the rows |

B^256 ≤ 2^-293.693. The smallest N with B^N ≤ 2^-128 is 112 (V2 Section 8).

**Arithmetic certified [s19, `swarm/s19-rigorous-numerics/certify.log`, `up_l3.log`, `up_l5.log`].** An independent arithmetic with rational enclosures, and two reruns of the floating-point convolutions with software upward rounding and with tracked rounding error, certify the evaluation of every one of the twelve cited row formulas: each printed row is an upper bound of the value of its formula. They do not certify the formulas, which are proved or cited where each row says. The certified rows sum to B ≤ 0.451485788059 with upward-rounded inputs and to 0.451485788074 with the tracked-error inputs. One row is weaker under the second certificate only: the range-state part of T_5in, by 1.1·10^-11. Taking the larger of the cited and that value in every row gives B ≤ 0.451487605676. For the cited B, 256·log2 B lies in [−293.693878225, −293.693878224], so 2^-293.693 is the bound; for the weakest B it lies in [−293.693878216, −293.693878215], and the same figure holds. ε(0) is the same to eighteen digits for all three, because ε_pow dominates. Before this, π_3 and the range-state row were proofs only if the C compiler honoured the upward rounding mode.

**Machine-checked [Lean, `Chain.lean`].** The rows sum to 0.451487605665 (`rows_sum`); B^256 ≤ 2^-293 and the smallest N with B^N ≤ 2^-128 is 112 (`B_pow_256_le`, `B_pow_112`). The fractional exponent is not in Lean. The row bounds themselves are hypotheses there, and so are the moment hypotheses fed to Cantelli. Cantelli's inequality is in Lean (`cantelli`, `cantelli_strict`). Bernstein's inequality is not: it is cited (Boucheron, Lugosi and Massart 2013, Corollary 2.11), and it is the binding tail of the rows T_5in (energy) and T_Tin (`completeness-v2/v2.log` prints the Bernstein tails 1.049·10^-3 at L5 entry and 2.189·10^-21 at T). Cantelli alone carries only V2 Lemma 5.4 Steps 3 and 6 (s15 finding 1).

## 8. Final theorem (Task 4)

### 8.1 Requests chosen without oracle access

**Theorem 8.1 (completeness of F′ at C1) [proved, given M, L, K and C].**

*Model.* M of Section 1.1. H_FS, H_setup, H_dig, H_side and H_off are restrictions of one random oracle to disjoint namespaces, hence independent random oracles. The polynomial, the point and any prover coins are chosen without access to H_FS, H_dig, H_side or H_off; the request may depend on H_setup. H_FS, H_side and H_off are one Keccak sponge function on inputs separated by their first 32 bytes (soundness-final.md Section 0, G4, and R11). Their independence follows if Keccak-f[1600] is modelled as a random permutation, at a cost of N(N + 1)/2^513, which is not included in ε. No sponge-state collision term is carried for H_FS, as in the paper.

*Premises.* L1 to L17 (Section 4). K1 to K5 (Section 1.2), including the proof-of-work targets of C1's plan in K3. The cited results C (Section 1.3), with their sources. These are the paper's results listed there, including that accepted fold challenges are units (its Section 8.2, line 3782); the Hoeffding argument for ρ_0 and ρ_1 and the L2 row bound from `carry/argument.md`; g_k, the law on I and (31/128)·Id from `orbit.md`, `l5.md` and `ledger.md`; the encoding charge from `budget.encoding_bound`; the colex law from `range.md`; the witness compositions from soundness.md 1.5, `l5.md` and `D_notes.md`; the Rice cost from `l5.md`; 498 once-only sites from completeness.md 2.6; the tensor counts from `ledger.md` row Z; the offset site lengths of soundness-final.md E1; the planner outputs, including the plan-row fields of Section 2.5 and the proof-byte bound 75,163 that Lemma 1.2 reads; Bernstein's inequality (Boucheron, Lugosi and Massart 2013, Corollary 2.11). Results proved in other notes and used as stated: completeness.md Lemmas 6.1 to 6.4, 7.2, 7.3, 7.6 and 7.8 to 7.10; soundness.md 1.3; soundness-fprime.md 0 and 1.1; soundness-final.md P4 and its count H(256) of Section 7.1. One code reading outside K and L: the absorb-site enumeration of Lemma 1.2.

*Protocol.* F′ as specified by soundness-final.md Sections 1 and 2. That is E0 (side digest with its digest unit, SHAKE256 streams, byte window and capped Z_q samplers), E1 (keys E_h, F_h and T_{h+1} = F_h), E2 to E4 (prover, rows, realization (b), the norm check with R7), E5 (verifier constants, schedule digest, PROTOCOL_VERSION 9), E6 (admission, previews and the restart policy, restated here as Definition A and Section 2.4), and R1 to R11. The schedule digest binds the offset profile, the samplers and tags, C1's caps and (λ_FS, Q_max) = (50, 2^64). N_try,h = 4,096 at every stage is bound today through the plan digest's nonce width, not by a new field. N = 256 is prover policy and is bound nowhere (Section 2.4). Binding the new profile items needs a format change, because the schedule artifact has no field for them; that is open (soundness-final.md R10 and Section 2.1). The profile is a soundness-side declaration. This proof uses it only through the digest, which both sides compute alike. P_256 also satisfies points 3 and 4 of the verdict (P2).

*Policy.* P_256 of Section 2.4 with Definition A, N = 256 root phases and 4,096 nonces at each of L1 to T.

*Configuration.* C1, with caps L4 776,026,197, L5 1,603,011,704 and T 1,135,350,370; planner maximum 73,231 bytes and parser bound 75,163 bytes, both unchanged by the edit [measured, the catalog row's figure at 999b59f0]; MSIS table floor 169.070 bits, a lower bound, with 173.840 at fold 3 and 195.835 at fold 4 and at T [measured, planner at revision 999b59f0 plus the archived probe patch, neutral at factor 1.0 and equal to an unpatched build there; Section 1.3].

*Conclusion.* For every admitted request chosen without access to H_FS, H_dig, H_side or H_off, with M_0 the number of field challenge messages before the root loop,

Pr_M[P_256 does not output a proof that the verifier accepts] = Pr_M[P_256 aborts] ≤ ε(M_0) := B^256 + ε_pow + M_0·2^-161 + ε_samp + ε_coll,  ε_coll := N_d²/2^257,  N_d < 2^42.022 (Lemma 1.2(c)).

At C1, M_0 = 0 (K5), so the completeness error is ε(0) ≤ 2^-162.050187, below 2^-162.05. For an implementation that skips the side digest on proof-of-work search copies, N_d ≤ 50,721,536 (Lemma 1.2(a)) and ε(0) ≤ 2^-162.050939. From K2 alone, M_0 ≤ 2^32 − 1, and then the error is below 2^-129 with margin at least 0.517·2^-161.

| Term | Bound | Source |
|---|---|---|
| B^256 | B ≤ 0.451487605665, so at most 2^-293.693 | Section 7 |
| ε_pow | 6,419,200·e^-128 ≤ 2^-162.051 | Section 6.4 |
| M_0·2^-161 | 0 at C1 (M_0 = 0, K5); at most (2^32 − 1)·2^-161 from K2 alone | Sections 6.1 and 6.2 |
| ε_samp | 91,652,480·(99/2^32)^8 ≤ 2^-176.515 | Lemma 1.1 |
| ε_coll | N_d²/2^257 ≤ 2^-172.956 at N_d < 2^42.022 (digest on every proof-of-work search copy); ≤ 2^-205.807 at N_d ≤ 50,721,536 (digest skipped on search copies) | Lemmas 1.1 and 1.2 |

*Proof.*
- The equality is Theorem 3.10, since every output is accepted, for every oracle table.
- Work in M\* first. Lemma 4.1 of V2 gives {abort} ⊆ Pow ∪ Pre ∪ ⋂_n R_n. Pre consists of field pool failures in Y_0 (Section 6.3).
- V2's Lemma 4.2 was written for three oracles, and it holds for the five of M\*. H_dig is not prefix-keyed, so all of it is 𝒢-measurable, like H_setup. The fallback table of M\* is prefix-keyed, so it splits into the D_n like H_FS and H_off. So the R_n are independent given 𝒢.
- Lemma 4.2 and Corollary 4.3 of V2 give Pr_{M\*}[abort] ≤ Pr[Pow] + Pr[Pre] + B^256, once Pr[R_n | 𝒢] ≤ B for every n and every 𝒢-history.
- That bound is V2's Lemma 4.4 with the rows of Section 7. V2's Sections 6 and 7 prove the rows in M\*, where every Z_q offset is exactly uniform as the digit laws require, and Lemma 5.3′ replaces V2's Lemma 5.3 where they use it.
- Pr[Pow] ≤ ε_pow (Section 6.4) and Pr[Pre] ≤ M_0·2^-161 (Sections 6.1 and 6.2). Both read only H_FS. At C1, M_0 = 0 by K5, so Pr[Pre] = 0.
- Lemma 1.1 with X = {abort} adds ε_coll + ε_samp and moves the bound to M. Lemma 1.2 bounds N_d.
- ε(0) ≤ 2^-162.050187 < 2^-162.05 at N_d < 2^42.022, ε(0) ≤ 2^-162.050939 at N_d ≤ 50,721,536, and ε(2^32 − 1) < 2^-129 at both (`final.log` part G, exact rational arithmetic, exponents certified and rounded up; independently s19, whose enclosures give log2 ε(0) ∈ [−162.050939338132220, −162.050939338132219] at N_d = 50,721,536, and s05). □

*Machine-checked parts of this proof [Lean, `Chain.lean`, finite spaces].* The product bound Pr[⋂ R_n] ≤ B^N for chains that are independent given 𝒢, formalised as a kernel product (`Pr_all_chains_fail_le`; the hypothesis B < 1 of V2 Corollary 4.3 is not needed); Pr[abort] ≤ Pr[Pow] + Pr[Pre] + B^N from the inclusion of Lemma 4.1 (`transfer`); the union bounds (`Pr_exists_le`, `Pr_le_sum_of_cover`, `Pr_le_card_mul_of_cover`); the assembly ε = B^256 + ε_pow + M_0·2^-161 + ε_samp + ε_coll (`epsilon_bound`, `epsilon_bound_256`); the exhaustion and entry rows from their per-history hypotheses (`exhaustion_row`, `entry_row`, `entry_row_no_ratio`, `range_state_row`, `markov`). In Lean the inclusion of Lemma 4.1, the covering of Lemma 4.4, Lemma 1.1, the bounds on Pow and Pre, every numeric row bound and the product shape of the oracle model (V2 Lemma 4.2, freshness) are hypotheses.

*Remarks.*
- **What 2^-129 means.** It is ε(2^32 − 1), the u32 plan limit times 2^-161 plus 0.483·2^-161 for the other terms. Its margin below 2^-129 is at least 0.517·2^-161, and ε(2^32) already exceeds 2^-129 (`final.log` part G). The schedule's own value is ε(0) < 2^-162.05, which rests on K5.
- **What dominates ε(0).** ε_pow, the chance that one of the 6,419,200 proof-of-work searches exhausts its counters: more than 99.9% of ε(0). It is loose by 4.0 bits: charging each search at its own target gives 2^-166.054 (Section 6.4). The two offset-derivation terms cost less than 2^-172.
- **Digest count.** The 2^-162.05 bound holds for every N_d ≤ 2^42.18 and the 2^-129 bound for every N_d ≤ 2^47.52. Lemma 1.2 gives N_d < 2^42.022 with the digest on every proof-of-work search copy, and N_d < 2^25.6 with the digest skipped there. With the first count the headline has a factor 1.117 of room in N_d. The headline's last digits therefore depend on the plan's largest proof-of-work target, g = 12 (K3).
- **Older figures.** With V2's count M_0 ≤ 2^20 the bound is below 2^-140.999. Version 2's headline 2^-121.4454 holds with its pre-root tensor charge at M_0 ≤ 2^20, and without that charge for every M_0 ≤ 2^39.5.
- **Adaptivity.** The theorem already covers a request that depends on every oracle value outside its own root phases, because those values are in 𝒢. Section 8.2 treats the rest.

### 8.2 Adaptive requests (not refereed)

**Status of this section.** It is the work of one swarm worker (s10), merged here by decision D16. No referee has read it, s05's end-to-end review did not cover it, and nothing in it is in Lean. Its figures are recomputed in `final.py` part H with the N_d and ε(0) of Theorem 8.1. It depends on a quantifier of V2 that s10 did not re-derive; the check made for this merge is recorded after Theorem A. The final check (s21) found a gap in Steps 1 to 3 of Theorem A as s10 wrote them: the root-phase queries to H_dig have no prefix key, so they were neither queries at a prefix nor in the table of G_i. The Positions paragraph and Steps 2 and 3 below are repaired for it. The repair was made after the final check, and no one has read it. The section stays not refereed.

**Game AdC(A, Q).**
1. Sample the five oracles of model M, without the clause that the request is chosen without oracle access.
2. A, with its own coins, makes at most Q queries in total to H_FS, H_setup, H_dig, H_side and H_off. One H_off query returns one input's whole stream. The queries are q_1, ..., q_Q. V_i is A's coins plus the answers to q_1, ..., q_{i−1}, so V_i determines q_i.
3. A outputs an admitted request x\* at C1: a polynomial f with its honest root commitment and witness, a point r and the value.
4. P_256 runs on x\* with the same oracles. A wins if P_256 aborts or the verifier rejects.

By Theorem 3.10, which holds for every oracle table and every admitted request, A wins exactly when P_256 aborts. Acceptance needs no change.

**Positions.** σ(x) is the sequence of messages that P_256 absorbs on x up to Σ_0, the end of Y_0. A 32-byte string δ *encodes* a prefix π at a given time if the queries so far chain to it: the answer at T_SIDE encodes the empty prefix; if δ′ encodes π′ and δ is the answer at T_SIDE ‖ δ′ ‖ LE64(|m|) ‖ m, then δ encodes π′ ‖ m. A query is *at prefix* π if it is an H_FS query whose key carries π, an H_side query whose chaining field encodes π⁻ with π = π⁻ ‖ m, or an H_off query whose key encodes π. A query *touches* x if it is at a prefix that strictly extends σ(x). idx is the index of A's first query that touches x\*, or ∞. Every root-phase query of P_256 to H_FS, H_side or H_off is at a prefix that strictly extends σ(x): the phase starts by absorbing the L0 nonce, and E_h for h ≥ 1, F_h and T_{h+1} follow it (L12, E1) [read]. A query to H_dig or H_setup is at no prefix and touches nothing, whoever makes it. P_256's root phases query H_dig for the terminal digests, so not every root-phase query is at a prefix.

**Committing adversary.** There is a function g with x\* = g(i, V_i) whenever idx = i < ∞. For any g, Eq_g is the event that idx = i < ∞ and x\* ≠ g(i, V_i). Committing adversaries include every search that simulates candidates and keeps a bad one, and every chooser that never touches its own request: requests that depend on H_setup, on the E_0 offsets, or on an outer protocol's challenges under other prefixes.

**Where non-adaptivity is used.**
- Theorem 3.10, Lemmas 3.1 to 3.9 and Lemma 1.2: not used.
- V2 Lemma 4.2 (𝒢 contains the request, and the oracle on D_n is independent of 𝒢): fails if A queried D_n before fixing the request.
- The rows of B, hypothesis (i) of Lemma 5.3′, and Sections 6.1 and 6.4 (each attempt's answers, codec candidates and proof-of-work checks are fresh): fail for the same reason. "No input queried before the attempts has such a prefix" speaks only of the prover's own queries.
- Lemma 1.1: Coll counts only P_256's digest queries. A's must be added.

**soundness.md F3 is not used and is wrong for F′ [proved, s10].** F3 prices adaptivity as the H_off query count times the probability of guessing a challenge. Under E0 the digest absorbs no challenge value, E_0 digests only the preamble and the statement, and P_256 is deterministic, so a chooser computes every key, offset and challenge of a candidate request with no guess. No theorem of this note uses F3.

**Offsets before the witness?** E_0 needs only the statement bytes, the commitment and the point, not f. Later keys digest prover messages, which a chooser that knows f computes by running the prover. So offsets are known before the witness is fixed exactly when the chooser can still vary f at a fixed σ, which needs two admitted polynomials with the same commitment and the same Y_0 messages. Knowing the offsets of a fixed request only lets the chooser test whether that request fails.

Write ε_side(Q) := 3·(Q + N_d)²/2^257, with N_d a bound on the H_side evaluations of P_256 (Lemma 1.2). It is a side-digest term. It is not the paper's ε_dig(Q, Q_dig) of (213), which concerns the terminal digest oracle H_dig and is a soundness term.

**Theorem A [proved by s10, given the premises of Theorem 8.1 and the V2 quantifier below; not refereed].** Take model M without the non-adaptivity clause, premises L, K (with K5) and C, and F′, P_256 and C1 as in Theorem 8.1. For every A with at most Q queries and every function g,

Pr[A wins AdC] ≤ (Q + 1)·ε(0) + ε_side(Q) + Pr[Eq_g].

A committing adversary wins with probability at most ε_ad(Q) := (Q + 1)·ε(0) + ε_side(Q). One that never touches its own request wins with probability at most ε(0) + ε_side(Q).

*Proof.*
- **Step 0.** Let Dig be the event that some H_side query of A or P_256 at a new input gets an answer equal to (a) an earlier H_side answer at another input, or (b) the chaining field of an earlier H_side or H_off query of A. With N := Q + N_d new answers, Pr[Dig] ≤ (N(N − 1)/2 + N·Q)/2^256 ≤ 3N²/2^257.
- **Step 1.** Claim: off Dig, if q_j has chaining field d(π) for a prefix π that P_256 processes on x\*, then d(π) encodes π at time j. The proof is by induction on |π|. By (a) the only input whose answer is d(π) is the input I_π of P_256's digest step. By (b) it was queried before q_j, hence by A as some q_k with k < j. For empty π its answer encodes the empty prefix; otherwise the chaining field d(π⁻) of q_k encodes π⁻ by induction. Consequence: off Dig, a root-phase query of P_256 whose input equals some q_j makes q_j a touch. This is immediate for H_FS. So if idx = i, no root-phase input is among q_1, ..., q_{i−1}, and two phase queries at different prefix keys have different inputs.
- **Step 2 (repaired after the final check).** Fix i ≤ Q and put x_i := g(i, V_i). Experiment G_i runs P_256 on x_i. Its Y_0 queries are answered by the real oracles. Its queries to H_dig and H_setup are answered by the real oracles throughout, in Y_0 and in every root phase, as in the proof of Theorem 8.1; they have no prefix key. Its root-phase queries to H_FS, H_side and H_off are answered from a table keyed by P_256's own (oracle, prefix, site, index). Each new key takes the real answer if the real input is neither among q_1, ..., q_{i−1} nor an earlier input of this run, Y_0 included, under another key, and a fresh uniform answer otherwise. The history 𝒢 consists of V_i, Y_0's answers and the whole tables of H_dig and H_setup; x_i is a function of it. Every phase answer of G_i to an H_FS, H_side or H_off query is uniform and independent of 𝒢 and of earlier phase answers: a fresh answer is so by construction, and a real answer is the value of H_FS, H_side or H_off at an input that is outside q_1, ..., q_{i−1} and was not queried earlier in the run, which is uniform given V_i and the earlier answers by lazy sampling and independent of the tables of H_dig and H_setup because the five oracles are independent (M). The phase answers of H_dig and H_setup are not fresh. They are 𝒢-measurable, which is how V2 Lemma 4.2 is applied to the five oracles in the proof of Theorem 8.1 (H_dig is not prefix-keyed, so all of it is 𝒢-measurable, like H_setup). So G_i is P_256 in model M_1 on the phases, conditional on a history 𝒢. For every 𝒢-history: Pr[Pow | 𝒢] ≤ ε_pow, because every search is in a phase (Section 6.4); Pr[Pre | 𝒢] = 0 (K5, Section 6.3); Pr[⋂ R_n | 𝒢] ≤ B^256 in M\* (V2 Lemma 4.2, Corollary 4.3, Section 7); and passing from M_1 to M\* on the phase offsets costs at most ε_samp (Lemma 1.1 step 2). Hence Pr[G_i aborts] ≤ B^256 + ε_pow + ε_samp ≤ ε(0). For i = ∞ use V_{Q+1} and x\*.
- **Step 3 (repaired after the final check).** On W_i := {win, idx = i, x\* = x_i, not Dig}, the real run is the run on x_i, and G_i reads the real answers throughout. For Y_0 and for every query to H_dig or H_setup this is the definition of G_i. For a root-phase query to H_FS, H_side or H_off, Step 1 gives that its input is not among q_1, ..., q_{i−1}. Its input is also not an earlier input of the run under another key: H_FS keys carry the prefix, and off Dig (a) distinct prefixes that P_256 processes have distinct digests, by the induction of Lemma 1.1 step 1, so two H_side or H_off queries of the run under different keys have different inputs, in Y_0 and in the phases alike. So every new key takes the real answer, and G_i aborts. Hence Pr[W_i] ≤ ε(0) for i ≤ Q and for i = ∞.
- **Step 4.** {win} ⊆ Dig ∪ Eq_g ∪ W_∞ ∪ ⋃_{i≤Q} W_i. A union bound finishes. □

**The V2 quantifier (s10 issue 4) [read for this merge; not re-derived line by line].** Step 2 needs Pr[R_n | 𝒢] ≤ B "for every 𝒢-history" (completeness-v2.md lines 124, 152, 280 and 287), where 𝒢 holds the E_0 offsets: their key precedes the L0 nonce, so they are outside every D_n. The adversary may have chosen the request after seeing them. If a row of B used that the E_0 offsets are uniform, V2 would be wrong as written. I read each row's proof for such a use and found none.
- **ρ_0** (L0 range). The cells are the root polynomial's digits, which carry no offset (R1). The bound uses their magnitude 64 and the fair signs of the L0 fold challenge, which is in D_n (`carry/argument.md` line 37; L15, L17).
- **ρ_1** (L1 range). The E_0 offsets change the values of the opening digits ê_0 inside S_1. The bound uses only that every cell of S_1 is a base-8 digit of magnitude at most 4, which holds for every offset value, and the fair signs of the L1 challenge, in D_n (`carry/argument.md` line 37; L16, L17). completeness.md 2.4 says of the S_1 and S_2 bounds that they "use coefficient ranges only and never assume uniform cells".
- **ρ_2 and π_3.** Both are stated "for every legal S_2" (completeness.md Lemma 7.2; hr.md Section 3, "π_3 takes the supremum over legal S_2"). The fresh answers they average over are u^(2) and the cells drawn at T_2 and E_2, all keyed after the L0 nonce.
- **T_4in to T_Tex.** V2 Lemma 5.4 conditions on every answer except chain_n's L2 and L3 masks, u^(2), u^(3) and the T_2, E_2, T_3 and E_3 offsets, and assumes only that S_2 is legal. V2 7.2 to 7.7 and hr.md Section 4 use offsets and field cells of levels 3 to 5. hr.md line 26: "𝒢 holds only the request and the oracle values at inputs without an L0 nonce." Its line 27 adds that "every offset, mask, field cell and response offset of chain_n is an answer in D_n", which is not literally true of the E_0 offsets; no bound of hr.md reads them, since its bounds concern S_3 and S_5.
- **δ.** Tensor and codec events inside the phase.

So no row of B uses uniformity of the E_0 offsets, and Remark 3 below is not needed. What I did not do: re-derive V2 Sections 7.4 to 7.7 and hr.md Section 4 line by line. I checked which answers each names as fresh.

**Remarks.**
1. With at most R ≤ Q distinct roots touched, the bound is (R + 1)·ε(0) + ε_side(Q) + Pr[Eq_g].
2. The theorem has the same shape and the same hypothesis as the paper's Proposition 10.3, whose bad set is "fixed before either output of the pair is first queried" (lines 4357 to 4368).
3. If some row of B did use E_0 uniformity, the root would move to the E_0 key and the committing condition would become "the request is fixed before A derives its E_0 offsets".
4. Without K5 (M_0 > 0), rooting at the first H_FS key of Y_0 gives (Q + 1)·ε(M_0) [argued by s10, not written out].
5. For the unedited protocol the same steps apply to a bound that is uniform over honest histories (the paper's Definition 10.8), not to the averaged premise (154) alone [argued by s10].
6. At Q = 0 the theorem gives ε(0) + 3N_d²/2^257 ≤ 2^-162.0479, slightly weaker than Theorem 8.1, because Dig is charged on top of ε_coll.

**A linear loss is unavoidable [proved in form, s10].** Fix f. For new points r_j simulate P_256 on (f, r_j), and output the first request whose simulation aborts. This adversary is committing. T candidates succeed with probability about T·p, where p is the true abort probability, which is only bounded above by ε(0). So no bound independent of Q exists. The cheapest version settles only the first proof-of-work search: about 2^12 H_FS queries per candidate and exhaustion probability 2^-184.69, hence about Q·2^-196.7, which is 2^-132.7 at Q = 2^64 and 2^-116.7 at Q = 2^80 [argued by s10, with g = 12]. The gap to Theorem A is about 2^34.6: the union over 6,419,200 searches per root times 2^12 queries per candidate.

**Proposition B [proved by s10; not refereed].** Assume that Y_0 absorbs a fixed number of messages and that σ(x) fixes the root commitment and the point [read by s10, not re-checked by anyone]. Let Adv_bind be the best probability of producing two distinct admitted polynomials with one root commitment, for an algorithm that runs A twice. Then

Pr[A wins] ≤ (Q + 1)·ε(0) + ε_side(Q) + Q·√Adv_bind.

*Proof.* Put p_i := Pr[win, idx = i, not Dig]. Rerun A from query i with the same V_i and the same H_setup table, and fresh answers elsewhere. Both runs satisfy the event with probability at least p_i² (Jensen). Then q_i sits at one prefix that extends both σ(x) and σ(x′), so the commitments and the points agree. The case x ≠ x′ is a collision, of probability c_i. For x = x′, put a_x := Pr[win, idx = i, x\* = x, not Dig | V_i, H_setup] ≤ ε(0), by Steps 2 and 3 with constant g; then Σ a_x² ≤ ε(0)·Σ a_x. So p_i² ≤ c_i + ε(0)·p_i, Solving the quadratic gives p_i ≤ (ε(0) + √(ε(0)² + 4c_i))/2 ≤ ε(0) + √c_i. For each i the rerun from query i is an algorithm that runs A twice, so c_i ≤ Adv_bind. Summing over i ≤ Q gives p ≤ Q·ε(0) + Q·√Adv_bind directly; no Cauchy-Schwarz step is needed (checked after the final check). Add W_∞ and Dig. □

**Outside the committing class.** There is no feasible attack known there, because it needs many colliding polynomials for one root, and no tight proof. Proposition B is the only bound, and it is weak: if Adv_bind is read as 2Q·2^-169.07 for the 169.07-bit instance, Q·√Adv_bind is 2^-24.0 at Q = 2^40 and exceeds 1 at Q = 2^64 (2^12.0) [exact, `final.log` part H]. For an unbounded chooser the commitment is compressing, so an aligned colliding polynomial plausibly exists [guess, s10]; adaptive completeness cannot be statistical by this route.

**Numbers [exact, `final.log` part H].** With N_d < 2^42.022 and ε(0) ≤ 2^-162.050187:

| Q | (Q + 1)·ε(0) | ε_side(Q) | ε_ad(Q) |
|---|---|---|---|
| 0 | ≤ 2^-162.05018 | ≤ 2^-171.371 | ≤ 2^-162.04793 |
| 2^40 | ≤ 2^-122.05018 | ≤ 2^-170.736 | ≤ 2^-122.05018 |
| 2^64 | ≤ 2^-98.05018 | ≤ 2^-127.415 | ≤ 2^-98.05018 |
| 2^80 | ≤ 2^-82.05018 | ≤ 2^-95.415 | ≤ 2^-82.05005 |

ε_ad(Q) ≤ 2^-64 for every Q ≤ 2^95.56, and ε_ad(Q) ≤ 2^-40 for every Q ≤ 2^107.70. These figures are for committing adversaries only. s10's own table used N_d = 50,721,536 and differs in the last digits (`swarm/s10-adaptive-requests/numbers.log`).

**The paper.** Its completeness statements quantify over fixed requests: Definition 3.6 (line 1670) and Theorem 10.9 (lines 4526 to 4540). Corollary 10.51 (line 6503) assumes independence of the setup. Proposition 10.3 is adaptive search on the soundness side only. The unedited protocol has the same open question [read, s10].

## 9. What is and is not established (Task 5)

**Proved here.**
- Theorem 3.10 (acceptance), with Lemmas 3.1 to 3.9. This covers every verifier check of F′ as soundness-final.md specifies it, including R7's norm check, the integer and mod-q carry conditions of Lemma 3.3, and digest agreement at the E1 keys under the digest unit of E0 (Lemma 3.2). It holds against the paper's verifier, which rejects a zero tensor factor, and against the code's, which does not test it (Section 6.3).
- Lemma 1.1, which charges ε_samp for the capped sampler and ε_coll for digest collisions.
- Lemma 1.2, the honest digest count: N_d ≤ 50,721,536 from the code's absorb sites and the planner's proof-byte bound when the digest is skipped on proof-of-work search copies, and N_d < 2^42.022 when it is evaluated on them.
- Lemma 5.3′ and its ratio form, which close W3, with freshness taken at the E1 keys.
- The per-message codec bound 2^-161 and the per-search proof-of-work bound e^-128, from the code rules under M.
- The absence of a pre-root tensor-factor event.
- The twelve-digit term table and the final ε as a function of M_0 (`final.py`, exit 0, exact rational arithmetic with certified upward rounding).
- Theorem 8.1, the assembly.
- The arithmetic of ρ_0 and ρ_1 from the inputs L15 to L17 (`fixes-final/code_facts.py`, exit 0).

**Proved by one worker, not refereed.**
- Theorem A and Proposition B of Section 8.2 (s10). Theorem A covers committing adversaries. It depends on V2's quantifier over 𝒢-histories; the merge check found no row of B that uses uniformity of the E_0 offsets, by reading which answers each row names as fresh, not by re-deriving the rows.

**Proved in cited archive notes.**
- V2 (completeness-v2.md). Lemmas 4.1 to 4.4 and 5.4, Sections 6 to 8, B ≤ 0.451487605665. Its Lemma 5.3 is superseded by Lemma 5.3′. Its line 386 printed B^256 ≤ 2^-293.694, which was a rounding to nearest; it now reads 2^-293.693, the bound.
- HR (hr.md). π_3 ≤ 0.119194 and the L5 even and odd bounds, under L.
- completeness.md. Lemmas 6.1 to 7.11 as V2 uses them.
- soundness.md 1.3. The lift-route quotients are unchanged.
- soundness-final.md. The specification itself, the row algebra and U3 (P4), and Proposition G3 with Lemma 6.4′ and Proposition 6.5′ (6.2). This note uses its soundness results only to name the norm convention, not as completeness steps.
- Archive B. The Hoeffding argument for ρ_0 and ρ_1, the L2 row bound, g_k, the law on I, the encoding charge, the colex law (cited, not re-proved).

**Machine-checked in Lean.** Three files, Lean 4.36.0 with the ArkLib Mathlib. The final check (s21) reran all three: each file checks with exit 0 under Lean 4.36.0 with warnings as errors, has no `sorry` and no `axiom`, and every printed theorem depends only on propext, Classical.choice and Quot.sound. The counts 11, 29 and 42 below are the theorems whose axioms are printed; the files declare 26, 51 and 57 theorems and lemmas.
- `offset/lean/OffsetDigits.lean`, 11 printed theorems (`offset/lean/check.log`). The digit laws D1 to D3 and the energy statements behind V2 Lemma 5.1.
- `swarm/s15-lean-probability/Chain.lean`, 29 printed theorems (s15). The probability skeleton over finite spaces: the product bound for chains independent given 𝒢 (`Pr_all_chains_fail_le`), the transfer from V2 Lemma 4.1 (`transfer`), the assembly of ε (`epsilon_bound`, `epsilon_bound_256`), the union bounds (`Pr_exists_le`, `Pr_le_sum_of_cover`, `Pr_le_card_mul_of_cover`), identical-until-bad for Lemma 1.1 (`abs_Pr_sub_le_bad`), the identity of Lemma 5.3′ (`E_sel`, `first_admitted`, `sel_of_first`, `sel_of_none`), exhaustion (`Pr_exhaust`, `Pr_exhaust_le_exp`), the ratio form (`first_admitted_ratio`; `first_admitted_ratio_bound` and `cond_le_of_forall_masks` under the split of Section 5), the odd L5 term (`first_admitted_no_ratio`), the row shapes (`exhaustion_row`, `entry_row`, `entry_row_no_ratio`, `range_state_row`, `markov`), Cantelli (`cantelli`, `cantelli_strict`), the sum of the rows (`rows_sum`), and B^256 ≤ 2^-293 with N = 112 (`B_pow_256_le`, `B_pow_112`).
- `swarm/s16-lean-algebra/Accept.lean`, 42 printed theorems (s16). The algebra of acceptance: the digit expansions and carry conditions of Lemma 3.3(a), (b), (c) and (e), the edited rows of Lemma 3.4 over any commutative ring, the algebra of Lemma 3.5(b), the shifted norm identities of Lemma 3.7 for every k, the sibling-difference cancellation, the fused claim of Lemma 3.8, and the misplaced-γ difference (`misplaced_gamma`, `misplaced_gamma_ne`).
- **Not in Lean.** Bernstein's inequality, the binding tail of T_5in (energy) and T_Tin. That the oracle model has the product shape the theorems assume: V2 Lemma 4.2, hypotheses (i) to (iii) of Lemma 5.3′, and freshness are hypotheses. The deterministic inclusions of V2 Lemmas 4.1 and 4.4. Theorem 3.10 as a statement about a protocol run, and Lemmas 3.1, 3.2, 3.9 and 3.3(d), (f), (g). Lemma 1.2. Every numeric row bound, the moment hypotheses fed to Cantelli, and ε_pow, ε_samp, ε_coll as numbers. That the code's digit loop and gadget match the Lean definitions. Section 8.2.

**Certified numerically.**
- `final.py` parts C, F, G and H: exact integers and fractions; every printed exponent is checked against a rational bound of the power of two and rounded up (exit 0).
- s19: all twelve rows of B are upper bounds, by rational enclosures and by two reruns of the convolutions that do not trust the rounding mode; ε_pow ≤ 2^-162.051, ε_samp ≤ 2^-176.515 and the N_d thresholds hold; 2^(g+7)·ln(1 − 2^-g) ≤ −128 for every g in 1 to 57. s19 did not check the mathematics behind each formula, nor the counts 498, 91,652,480 and 50,721,536.
- s05: the assembly of Theorem 8.1 recomputed, including ε(0) at N_d = 2^41.614 and 2^42.022.
- s03: the sampler laws, the total variation of one capped draw and D, exactly, in two independent implementations.

**Premises now measured on real code [run].** A run is a sample of the unedited protocol on the published row, or of a stated prefix of the edit.
- L1 to L17, in every part the unedited prover makes observable: 19 transcripts, 1,961 checks, 0 failures (s11). Not observable: independence under M and the cited mask laws, the keys E_h, T_h and F_h, "no un-offset digits", ϑ, the z_linf_cap branch, a natural retry.
- K1 to K4, each by a run (s12). K5 by the published row's plan and events (referee-fixes, s13) and by C1's own plan (s12).
- Lemma 1.2's per-transcript counts against an instrumented prove: 1,009 prover-message absorbs, 40 public absorbs, 7 previews, 1,059 live steps (s13). The count for discarded previews rests on code structure.
- The proof-byte model: fixed sections exactly 49,556 bytes; a real proof 70,776 bytes (s14).
- The planner patch is neutral with its flags unset, against a true unpatched build (s14).

**Verified by independent referees and swarm workers.**
- referee-v2-a. V2's Theorem 7.9 chain, its constants, the packing port, the exact Lemma 5.3 toy and the C1 planner diff.
- referee-v2-b. Premise L against six real dumps, and an independent simulation with no bound violated.
- referee-soundness. Soundness of F′ at C1 apart from G1 and G2, U3 in the paper's row list, and convention N's identity.
- referee-completeness. Version 1, whose W1 to W6 were applied in V2.
- referee-final. The first version of this note and of soundness-final.md. It found 3 errors and 5 gaps and no break of Theorem 3.10, 8.1 or F. Its findings are applied here (`fixes-final/CHANGES.md`). A further checker read the new parts of that revision (`referee-fixes.md`): K5 holds by a run, Lemma 1.2 holds with no missed absorb site, L15 to L17 hold, and ε(0) ≤ 2^-162.050939 reproduces at N_d = 50,721,536. It notes that many checks in `fixes-final/code_facts.py` are substring citations or hand-typed constants and cannot fail on a code change; `swarm/s13-code-facts/code_facts2.py` replaces them with 79 extracted facts and 145 mutations, each of which the check catches.
- **s05, the end-to-end referee of this note.** It read the whole previous revision and found no break of Theorem 3.10 or 8.1. It verified the chain from the per-stage bounds to B, the independence of the 256 chains given 𝒢, Lemma 5.3′ (exact on 200 random toy laws, with a failing control), Lemma 1.1, Lemma 1.2, every row of Theorem 3.10 and the arithmetic of Theorem 8.1. Its verdict: it would sign Theorem 3.10 as stated, and Theorem 8.1 after its changes 1, 2 and 3. All fourteen of its changes are applied here, except that the 64-element clause of K1 is kept and marked as not load-bearing. s05 did not check: the numeric constants of V2 and HR; K5 by a run; L and K line by line; the Lean file; the planner; the scripts line by line. s05 has not read this revision, and in particular not the restated Lemma 1.2, Section 6.3's second half or Section 8.2.
- s19. The arithmetic, as above.
- s15 and s16. The Lean files, as above.
- s11, s12, s13, s14. The premises, as above.
- s09. The three Keccak functions are one sponge function; the separation is the first 32 input bytes; R11 is needed. The sponge indifferentiability theorem is quoted from memory, and the composition into the paper's extractor is argued only.
- s03. The derivation of E0 in an independent Rust crate and a Python reference, byte-identical on 167 vector lines and equal to the documents' script; the digest unit as the point on which Lemma 3.2 depends.
- s20. One specification merged from the two documents and the two toys, with an audit of their differences.
- s18. An independent simulator of chain_n at C1 with a hill-climbing adversary over S_2 found no rate above its bound. Worst input all −8: L3 0.0904 expected bad coordinates against π_3 ≤ 0.1192 (1,000,000 chains), chain failure 0.0892 against B ≤ 0.4515. L0, L1 and L2 extreme inputs by exact law: 6%, 5% and 4% of ρ_0, ρ_1, ρ_2. This is sampled and proves nothing. π_3 is the only term of B within a factor 2 of its measured value.
- s10. Section 8.2. Not refereed.
- Theorem 3.10, Lemma 1.1 and Lemma 5.3′ were read by referee-final and by s05, and their algebraic and probabilistic skeletons are in Lean. They were not independently reproved as protocol statements.

**Assumed.**
- M. H_FS, H_setup, H_dig, H_side (SHA3-256) and H_off (SHAKE256) as independent random oracles, H_FS with full-prefix keys and no sponge-collision term; a request chosen without oracle access (Theorem 8.1) or by a committing adversary (Theorem A). The departure of the concrete offset derivation from ideal offsets is not assumed away. It is charged in ε by Lemma 1.1.
- Independence of the three Keccak-based functions H_FS, H_side and H_off is reduced to the random-permutation model for Keccak-f[1600] and R11 (swarm s09). Open: the quoted indifferentiability theorem was not re-derived, and A1 for the transcript sponge is the paper's. The tags of the edit (T_SIDE, T_OFF and the v9 renamings) are not in the code at 999b59f0; their separation from the leading 32 bytes of the code's real inputs is checked (s09, `swarm/s09-oracle-independence/cost_and_prefix.log`; `soundness-final/final_checks.log` part 1).
- L1 to L17 and K1 to K5. Read from code, corroborated and partly measured as listed, not proved.
- The largest proof-of-work target of C1's plan, g = 12 (K3). Lemma 1.2(b) and (c) and the last digits of the headline depend on it.
- The planner's proof-byte bound 75,163 in Lemma 1.2. The fixed part of the model equals a real proof's fixed sections (s14). Theorem 8.1 tolerates a per-transcript count up to 2^32.56 with the digest on search copies.
- The cited constants and paper results of Section 1.3, used as stated, and Bernstein's inequality.

**What runs in real code [run]. The full edit has never run as one piece.**
- **The restart policy on the unedited protocol (s04).** P_256 without the offsets, on the published fp32 rows at 20 and 30 variables. The unforced path is byte-identical to the unedited prover on 6 proofs. After 1 and 3 forced restarts at each level, 22 proofs verify with a verifier built from unpatched 999b59f0, and a one-bit change is rejected. 256 exhausted phases abort cleanly. Every restart was forced: each stage admitted nonce 0 in every run. The field-pool and zero-tensor restart branches compiled and never executed.
- **A prefix of F′, arm A (s01).** The side digest inside the sponge object, the SHAKE256 offset oracle, PROTOCOL_VERSION 9 with v9 tags, and response offsets at L2 to L5 with the verifier's two subtractions and the shifted per-claim bound, at 30 variables. Four inputs verify. Four negative controls with k = 0 reject, and 4,420 tampered proofs are rejected. No P_256, no C1 cap, no schedule-digest binding.
- **A prefix of F′, arm B (s02).** The same prefix, written independently, with the C1 cap in the 30-variable row and P_256 restarting on stage exhaustion. Four inputs verify; 61 of 61 bit flips are rejected; forced exhaustion at L3 for two phases and at T for one phase gives verifying proofs, and at L1 for 256 phases the prover aborts with no output. It binds the profile by 84 bytes appended to the instance descriptor, which is its own format.
- **Sizes.** The edit adds no message and leaves the planner maximum (73,231 bytes, the catalog row at 999b59f0) and the parser bound (75,163) unchanged. Every measured proof has the response offsets only; no proof with inner offsets exists. Measured on six non-zero inputs over the two arms, proofs are about 70,750 bytes with or without the response offsets: 70,715 to 70,788 bytes unedited and 70,712 to 70,760 edited, each input moving by −32 to +31 bytes (s01, s02) [run]. That the inner offsets leave the typical size unchanged is expected from the wire format (offsets are never sent, and the maximum 73,231 is a bound for any terminal response under the cap) but is not measured. An input whose unedited proof is unusually short loses that: the all-zero input has an unedited baseline of 68,505 bytes in arm A and 68,507 in arm B, and 70,730 bytes with the response offsets in both. A restart changes the length by a few tens of bytes through the kept nonces, which are LEB128 (70,751 bytes unforced, 70,780 after one restart, 70,743 after three; s04).
- The toy (`accept_toy.py`) runs one F′ fold over a small ring. It does not run a schedule, P_256's root loop or any C1 parameter (Section 3.10 lists what it lacks).
- The planner figures come from revision 999b59f0 plus the archived probe patch, which is neutral at factor 1.0 (Section 1.3).

**Not implemented.**
- The inner offsets of variant Q: u_t, u_F1, u_F2 and u_e, u_H1, u_H2, the primed rows (100′) to (106′) and (47′), the α-evaluation changes on the lift route, the residual on the quotient-free route, and the capture of the key E_h. The capped Z_q sampler exists in both arms and has no call site. Nothing that ran is evidence for or against them.
- The schedule-digest binding in a real format (R4, R10). The schedule artifact has no field for an offset profile or for (λ_FS, Q_max).
- C1 through the planner. C1 is not producible from the bare revision; s02 edited one row by hand.
- A digest that skips proof-of-work search copies. Both arms evaluate H_side on them, which is why Theorem 8.1 is stated with Lemma 1.2(c).
- The restart on a zero tensor factor or a field pool failure, in s02's prefix. The prover-side zero test on the tensor factor does not exist in the code (Section 6.3).
- Non-default feature builds (`transcript-blake2b`, `keccak256-digests`), other backends, chunked or multi-group Euclidean folds.

**Not proved.**
- Completeness against an adversary that can change the polynomial after querying its own request's challenges. Theorem A covers committing adversaries with error (Q + 1)·ε(0) + ε_side(Q), and is not refereed. Outside that class only Proposition B holds, and it is vacuous at Q = 2^64. soundness.md F3's estimate (a guessing term) is not used and is wrong for F′.
- Bernstein's inequality is cited, not formalised.
- The model assumptions: the random-oracle model, A1 for the transcript sponge, the random-permutation model for Keccak-f[1600], and the sponge indifferentiability theorem as quoted.
- A prove and verify run at C1 with the full edit, or with the unedited protocol. C1's plan is printed (s12) and s02 ran its prefix with the C1 cap.
- A natural restart or a naturally rejected attempt under offsets. Every run was admitted in root phase 0 unless forced.
- Abort rates in code. s18's simulation is the only measurement, and it is sampled.
- Open specification choices. The linear coordinate order inside an inner-offset site (s03 O10) can be fixed only against the code when the inner offsets are implemented. Whether N = 256 is bound into the schedule digest. The byte format of the digest binding. `swarm/s20-normative-spec/spec.md` items B9 to B16 list the rest.
- Anything about soundness. G1 and G2 are closed in soundness-final.md, and its profile (50, 2^64) enters this note only through the schedule digest. One finding of this merge belongs there: the code at 999b59f0 omits the paper's rejection of a zero tensor factor (Section 6.3).

## 10. Files

| Path | Content |
|---|---|
| `offset/completeness-final.md` | this note |
| `offset/completeness-final/final.py`, `final.log` | parts A to H: decomposition windows, carry bounds and the byte window sampler; shifted-norm bounds and widths; nonce widths and proof-of-work bound; codec pool bound and plan count; the twelve-digit table; the capped sampler, the Z_q draw count D, the three counts of Lemma 1.2 (the live and preview count imported from `fixes-final/code_facts.py`, the proof-of-work targets read from `swarm/s12-codec-plan/plan_C1.log`) and ε_coll; ε(M_0) at M_0 = 0 and 2^32 − 1; the figures of Section 8.2. Exact rational arithmetic; printed exponents are certified and rounded up. Run `python3 -I final.py > final.log`; exit 0, about 10 s |
| `offset/fixes-final/code_facts.py`, `code_facts.log` | the code facts of the fixes, each citation checked against the pristine sources: (1) Lemma 1.2's count and the enumeration of absorb sites; (2) L15 to L17 and ρ_0, ρ_1 recomputed; (3) K5; (4) the Stage 2 oracle (W2); (5) the preview and commit lines of K4; (6) the planner patch and reruns. Run `python3 -I code_facts.py > code_facts.log`; exit 0 |
| `offset/fixes-final/planner-rerun/` | the C1, factor-1.0 and published planner reruns of Section 1.3, with their exit codes |
| `offset/fixes-final/CHANGES.md` | one entry per referee-final finding |
| `offset/completeness-final/accept_toy.py`, `accept_toy.log` | the toy F′ fold of Section 3.10, with the E0 digest and SHAKE256 derivation, the capped sampler, previews with proof of work, conventions N and S, realizations (a) and (b), and the negative controls; Stage 2 uses (γ eq̃ + ζ_bin eq̃_Ibin) as corrected. Run `python3 -I accept_toy.py > accept_toy.log`; exit 0, about 14 s |
| `offset/swarm/DECISIONS.md`, `offset/swarm/<id>/report.md` | the merge decisions D1 to D18 and the twenty swarm reports |
| `offset/swarm/s13-code-facts/code_facts2.py`, `code_facts2.log` | 79 code facts by extraction, 145 mutations, replacing the substring citations of `code_facts.py` for Lemma 1.2, K5, K2, K4 and the γ placement |
| `offset/swarm/s15-lean-probability/Chain.lean`, `offset/swarm/s16-lean-algebra/Accept.lean` | the Lean files of Section 9 |
| `offset/swarm/s19-rigorous-numerics/certify.py`, `cert_upward.c`, `cert_annealed.c` and logs | the certified table of Section 7 |
| `offset/swarm/s12-codec-plan/plan_C1.log`, `s12_analysis.log` | C1's plan, its proof-of-work targets and the per-target ε_pow |
| `offset/swarm/s11-layout-premises/` | the instrumentation patch, analysis scripts and logs behind the measurements of Section 4 |
| `offset/swarm/s01-impl-a/fprime.patch`, `offset/swarm/s02-impl-b/fprime.patch`, `offset/swarm/s04-restart-policy/restart-policy.patch` | the three partial implementations of Section 9 |
| `offset/swarm/s20-normative-spec/spec.md` | the edit as one diff against the paper, with the audit items B1 to B20 |
| `offset/soundness-final.md` | the specification (Sections 1 and 2), revised in parallel with this note for the swarm decisions. Its revision for referee-final corrected the code reference and the domain-string check in E0 and changed no rule of Sections 1 and 2. Outside them it rewrote Section 6.4 and N4 (W1), added the G4 assumption and Section 7.5, and marked F′ as not implemented |
| `offset/completeness-v2.md` (V2), `offset/hr.md` (HR) | the appendices |
