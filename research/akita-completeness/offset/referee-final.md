# Final referee report on completeness-final.md and soundness-final.md

Referee role only. I wrote neither document. Nothing was repaired. The only files I created are this report and the contents of `offset/referee-final/`.

Evidence labels used below.
- **measured** means I ran it in this round (`referee-final/recheck.py`, `recheck.log`, `rerun/`).
- **read** means I opened the paper text or the pristine code checkout `~/.cargo/git/checkouts/akita-deccb47facf8d8da/999b59f` and the claim matches what is written there.
- **inferred** means my own argument from what I read, not executed.

Counts. WRONG 3. GAP 5. VERIFIED 22. NOT CHECKED 9.

No finding breaks Theorem 3.10, Theorem 8.1 or Theorem F as stated. Three findings change what the operator may say to the author. They are W1, G1 and the effective-bits answer in Section 3.

---

## 1. WRONG

### W1. soundness-final.md lines 624 to 637 and line 777 (attack N4). The stated reason that k = 0 and k = 2 are unsound is false

Text. "So the extracted collision falls outside I(sch)" (line 633). "break of C1; the radius falls outside I(sch)" (line 777). `final_checks.log` lines 45 and 46 print PASS for the same claim.

Why it is false [inferred, and measured in `recheck.py` section 7].
- Extraction in Theorem 10.31 and Corollary 10.26 uses only the difference of two sibling responses. The document says so itself in P7.
- Siblings share the transcript prefix through the key F_h. The digest ignores challenge values (E0). So siblings read the same o^(h).
- Under convention k the check certifies ‖G ŷ^b − k·o‖ ≤ √S_max for b = 0, 1. The rows read G ŷ^b − o. The sibling difference of the rows' response is G(ŷ^1 − ŷ^0), and k·o cancels in the certified quantity too.
- So ‖z^1 − z^0‖ ≤ 2√S_max for k = 0, 1, 2. The collision radius 64·13²·S_max is the same in all three cases. The script confirms the bound does not depend on k.

The number (√S_max + 32√N_A)² in the table at lines 628 to 631 is a bound on a single response. No Module-SIS instance in the reduction reads a single response.

What is true about k ≠ 1.
- It violates the literal hypothesis C1 of Definition 9.2 and (184). Theorem 10.31 then cannot be quoted word for word. That is a statement about the proof text, not an attack.
- It rejects the honest prover. `accept_toy.log` shows this [measured].

Consequence. Theorem F is not affected, because R7 fixes k = 1 and Proposition G3 for k = 1 is correct. The task asked whether "the other formulation breaks". It breaks completeness and the verbatim hypothesis. It does not break soundness. The author will see this in one line, so the claim should not be sent as written. The row at line 533 (a key that includes a later message) is a different case and is correct, because there siblings read different offsets.

### W2. completeness-final.md line 165 (125′) and line 342 (Lemma 3.8, fourth bullet). γ is misplaced

Text at line 165. `γ(eq̃(r_v,x) + ζ_bin eq̃_Ibin(r_v,x)) w̃(x)(w̃(x)+1)`. Line 342 writes `γζ_bin·Σ ...`.

Correct value. `(γ eq̃(r_v,x) + ζ_bin eq̃_Ibin(r_v,x)) w̃(x)(w̃(x)+1)`. This is the paper's (125), soundness-final's (125′), the document's own last-round line 167, and the code (`akita-verifier/src/stages/stage2.rs:310-345`, where γ multiplies only the eq term) [read].

Counterexample. A prover that runs the sum-check on g of line 165 sends a final value with γζ_bin in front of the I_bin term. The verifier of line 167 computes ζ_bin. The two differ whenever v_W(v_W + 1)·eq̃_Ibin(r_v, r_2) ≠ 0 and γ ≠ 1, which is the generic case.

Consequence. No theorem breaks. The fourth part sums to 0 on honest inputs with either coefficient, so Lemma 3.8 holds once the display is corrected. It is an internal inconsistency in the specification the author is asked to read.

### W3. Stale or imprecise references

- soundness-final.md lines 527 and 821 cite `completeness-v2.md` and "abort below 2^−121.4454". The final completeness claim is 2^−129 in `completeness-final.md`.
- soundness-final.md line 74 cites `proof_stream.rs:990-1000` for the per-attempt clone. Those lines are in `grind`. The clone is in `FoldPreview::new`, about lines 956 to 975 [read].
- completeness-final.md K4 says commit "checks that the live sponge is the preview's starting sponge". In the code the start fingerprint is taken after the nonce absorb, and the live channel sends the same nonce first [read]. The conclusion drawn from K4 is unchanged.

Consequence. None for any theorem.

---

## 2. GAP

### G1. N_d ≤ 2^42 has no derivation anywhere

completeness-final.md lines 11, 95 and 574 cite soundness-final.md 5.3. That section (line 526) only asserts that the digest steps "are far fewer than the honest H_FS count". No count of absorbs exists in either document. The comparison figure is itself 2^42.022 under the code-only bound (line 466), which is above 2^42.

Missing lemma. A bound on the number of absorbs of one transcript under P_256. Theorem 8.1 needs N_d < 2^47.5 [measured, the sum stays below 2^−129 up to N_d = 2^47.525]. That is about 2^39 absorbs per root phase.

My estimate, not a proof. The proof is 73,231 bytes, so one transcript has well under 2^17 proof-message absorbs. With 256 phases and the 12,583,424 preview steps this is below 2^26, provided the statement and setup absorbs are small. I expect the gap to close easily. It is open today, and completeness-final says so itself at line 574.

### G2. ρ_0, ρ_1 and the L2 row bound rest on L0 and L1 layout facts that are not premises

`carry/argument.md` derives these by Hoeffding from 1,024 rows with cell magnitude 64 and 110 rows with magnitude 4, mask weight 31 + 4·10, and fair independent signs. L1 lists row counts only for L2 to T. None of these inputs is in L1 to L14.

I reproduced the arithmetic from the stated inputs [measured: ρ_0 = 0.0032792825 against the cited 0.0032792826, ρ_1 = 1.479e-9 against 1.5e-9]. I did not verify the inputs in code.

Missing lemma. Two premise lines for the L0 and L1 carry layout with code locations, of the same form as L1 to L14.

Consequence. ρ_0 enters B. If the inputs were wrong the headline would move. I have no evidence that they are.

### G3. Cited constants that no referee has rerun

"PROVED under premises" is accurate only because C is a premise. The following were quoted in every round and recomputed in none.
- π_3 from `annealed.c` and the odd K(h) table (V2 and HR numerics).
- The encoding charge ε(E*_4).
- The ρ_2 row bound.
- g_k numerics, namely the α = 0.48027 certificate, the annulus mass 0.00091 and the pool figures near 2^−79.
- The Rice cost formula, the 498 once-only sites, the tensor count 94, E_plan.
- The coefficient-route SIS bits from the planner.
- ε_int term by term against (188) to (194).

Already recomputed by earlier referees. Packing port, overlap 392, exact mean D, layout counts, variance and Cantelli, T_4in, r̄_4, the even constant, exhaustion terms, the B sum and B^256, the planner diff (referee-v2-a). Mask recovery on dumps, colex ranks below 2^98, operator norms at most 13, cell kinds, simulation (referee-v2-b). C1 radii, keys, core-SVP for the three ℓ2 instances, lift bounds (referee-soundness).

The two most load-bearing quoted-only constants, after opening the sources.
- **g_k and the law on I with second moment (31/128)·Id** (`admissionlaw/orbit.md`, `proof.md`, `annulus.md`). The isotropy statement is a real proof by the X-shift and odd-substitution symmetries. I re-derived it and checked a toy family exactly [measured: d = 16, weight 3, 1,280 of 4,480 kept, second moment exactly (w/d)·Id]. The numeric inputs are a written analytic argument plus exact scripts. Nobody reran those scripts in any round. I judge the structure sound and the numbers unverified.
- **ρ_0 and ρ_1** (`carry/argument.md`). A Hoeffding bound of a few lines. The arithmetic reproduces. The inputs are G2.

### G4. Model assumptions a cryptographer will question

- Model M and A2 treat SHA3-256 (H_dig), SHAKE256 (H_off) and H_FS as independent random oracles. H_FS is a Keccak sponge too (spongefish) [read]. Independence rests on domain separation by tags. `final_checks.py` checks this against a hand-typed list of domain strings. The list matches the code strings I read, but it is not extracted from the code.
- H_FS is used as a random oracle on message-prefix keys. Neither document carries a term for sponge-state collisions. The paper makes the same idealisation.
- Completeness is proved for requests chosen without oracle access. Adaptive requests are out of scope (soundness-final lists this as F3).

Missing lemma. An indifferentiability or domain-separation statement that covers all three functions jointly, or an explicit assumption line saying none is proved.

### G5. Provenance of the measured planner figures, and what the result is relative to

- The proof size 73,231 bytes and the SIS bits at C1 come from `/tmp/akita-w2/akita`. Its HEAD is 999b59f0, but 7 files are modified (+217 lines) and a `w2_probe` example is added [measured, `git diff --stat`]. The documents say "at revision 999b59f0". The patch is archived at `offset/pricing/planner-probe.patch`. The one hunk I read multiplies a cap by a factor that is neutral at 1.0. I did not read the whole patch.
- F′ and P_256 are not implemented. Every code citation supports the unedited protocol. The edited rows exist only in the documents and in the toy.
- Soundness is relative to about 35 quoted results of the paper. I checked the new ones (G1.4, G3). The rest rely on referee-soundness.md.

Consequence. Not a logical gap in either theorem. It bounds what "proved" means when the operator writes to the author.

---

## 3. The effective-bits table against the paper's own claim

Table arithmetic [measured, `recheck.py` section 8]. (195) gives 72.31 to 72.55 bits at Q = 2^42, 50.31 to 50.55 at 2^64, 34.31 to 34.55 at 2^80, and a vacuous bound at 2^128. These match the table in soundness-final.md 7.2.

What the paper claims [read].
- Table 14 states a "128-bit Module-SIS and 128-bit classical-ROM transcript target".
- (146) sets g = max(0, 128 + ⌈log2 D_alg⌉ − C), so that 2^−g·D_alg·2^−C ≤ 2^−128 per protected challenge.
- The code has `TRANSCRIPT_SECURITY_BITS: u16 = 128`, described as about 2^128 hash calls to make a protected challenge land in its bad set.
- The paper also says "The stated bounds take no credit for proof-of-work" and "The budget (195) does not use this factor". Appendix I.5 says the estimate is not a complete end-to-end security estimate.
- Neither the paper nor the code records a (λ_FS, Q_max) pair for fp32.

Answer. The table contradicts no theorem of the paper. It applies (195), (211), (214) and (215) correctly. It is not the quantity the paper advertises.
- The paper's 128 is a per-hash-query target with proof-of-work priced in.
- The table is an advantage bound at a fixed query budget with no proof-of-work credit. On the per-query scale it is 114.3 to 114.5 bits by (195) and 115.8 to 116.0 by (211). The difference to 128 is the work predicate. 4095/|E| = 2^−116.000, and a 12-bit predicate makes it 2^−128.000 [measured].
- With the weights of Remark 10.18, both the original and the edited protocol sit near 128 − log2 Q, which is 64 at Q = 2^64.

Who is right. Both, about different quantities. soundness-final.md 7.4 states the distinction correctly. The edit costs 0 bits at any common Q_max. A reader who sees "(50, 2^64)" next to the paper's "128-bit" will take it for a downgrade unless the cover note explains this.

---

## 4. VERIFIED

Consistency between the two documents (check 1).
1. Derivation points agree. u_t, u_F1, u_F2 at T_h = F_{h−1}. u_e, u_H1, u_H2 at E_h. o^(h) at F_h [read].
2. Windows agree. W_2 = [−136, 119], W_3 = [−16, 15], W_4 = W_5 = [−32, 31] [read].
3. Caps agree with C1. L4 776,026,197, L5 1,603,011,704, T 1,135,350,370 [read].
4. Norm-check convention agrees. R7, binding (92) unshifted, leaf of (90′) subtracts õ(r_virt), B′_0 = 63, B′_1 = 32, block 4,096 [read].
5. Sampler agrees. SHAKE256 under T_OFF, chunk 4,096, byte window sampler, Z_q sampler capped at 8 words [read].
6. Policy and count agree. P_256, 256 root phases, 256·(1 + 6·4,096) attempts [read, measured].
7. Profile (50, 2^64) and PROTOCOL_VERSION 9 agree [read]. The exceptions are W2 and W3.

completeness-final.md (check 2).
8. Lemma 1.1. Injectivity induction, identical-until-bad, D = 91,652,480, both terms [measured]. Conditional on G1.
9. Theorem 3.10, commitment row with offset target (104″) and scalar rows. The identity holds mod q and each lift stays inside its digit span for bases 8×11, 16×8, 32×7, 64×6, 2×32 [measured].
10. Theorem 3.10, shifted norm check. The (88′) identity holds on 2,000 random y with the plane-0 shift only. B′_0 = 63. 4096·63² = 16,257,024 < q/2. E_resp widths are 30 and 31 bits [measured].
11. Theorem 3.10, range check on the shifted response. |z| bounds 14,880, 5,952, 7,936, 13,888 are below q/2, and the admitted intervals match [measured].
12. Section 6.3. The tensor factor cannot fire before the root loop. Paper Figure 4 step 0 restricts it to the evaluation trace with k > 1, with (127) and Theorem 5.1(2) [read]. In the code the tensor reduction runs only at suffix trace levels and the terminal, and the root accepts only coefficient packing [read]. The code has no θ ≠ 0 rejection at all, so the charge is an upper bound on an event the code never tests.
13. Lemma 5.3′, hypotheses (i) to (iii) at keys F_h^(k), E_h, T_h. Freshness holds because each attempt's prefix ends with its own nonce. Admission reads only S_h and ω_k. T_{h+1} tags are distinct [inferred from the text and E0].
14. Final ε arithmetic by my own script with exact fractions. B = 0.451487605665, log2 B^256 = −293.694, log2 ε_pow = −162.051, log2 ε_samp = −176.515, total below 2^−129 [measured]. See the caveat in Section 7.
15. Pool rule. Exact binomial tail at most 2^−161 for messages of 1 to 64 elements, worst case 2^−184.2 at 30 elements [measured]. Longer messages not run.
16. Terminal units. q ≡ 5 mod 8 and the order of q mod 256 is 64, so the unit test is deterministic [measured, read `terminal/direct.rs:70-100`].

soundness-final.md (check 3).
17. Proposition G1.4. The paper's auxiliary input clause (akita.txt 4759 to 4767) lets aux = (z, O) be drawn independently of the challenge oracle and never reprogrammed. Stage keys encode messages only. Each offset is a function of messages at or before its stage and of the fixed O′. Remark 10.43 allows tables determined by source, prefix and aux. A checkpoint retry resamples the challenge J only, so no key changes [read, inferred].
18. Digest-collision term is zero in soundness. No step needs distinct offsets for distinct prefixes, and all-zero offsets give back the original protocol [inferred].
19. Proposition G3 for the chosen convention k = 1, through (90) to (93) [inferred, and the toy sum-check in `final_checks.log` part 2 measured]. Not the side claim, see W1.
20. Capped sampler. Total, deterministic, and the fallback is a fixed value, so soundness does not read its distribution [inferred].
21. Query profile and table arithmetic, Section 3 above [measured].

Premises (check 4).
22. All of L1 to L14 and K1 to K4 are stated as deterministic facts about code or the specification. Spot checks in code [read]. K1 pool rule (`jolt-transcript/src/challenge.rs`). K2 plan limit, rejected at count ≥ u32::MAX (`transcript_grinding.rs`). K3 nonce below 2^(bits+7), ascending scan, low bits zero (`jolt-transcript/src/pow.rs`). K4 preview and commit (`proof_stream.rs`, wording nit in W3). L6 centering threshold (`decomposition.rs:10-36`). L11 sampler uniformity (`sampler/stream.rs` doc comment only). L12 and L14 message order (`fold_grind.rs`, `fold/mod.rs`, `fold/challenges.rs`). All seven support the premise as used.

---

## 5. Reruns and the toy (check 6)

All three scripts rerun with `python3 -I` [measured].

| Script | Exit | Time | Output against stored log |
|---|---|---|---|
| `completeness-final/final.py` | 0 | 0.03 s | byte-identical to `final.log` |
| `completeness-final/accept_toy.py` | 0 | 13.6 s | byte-identical to `accept_toy.log` |
| `soundness-final/final_checks.py` | 0 | 0.06 s | byte-identical to `final_checks.log` |

Outputs are in `referee-final/rerun/`. Two PASS lines of `final_checks.log` (45, 46) assert the false claim of W1. The arithmetic they print is right. The conclusion attached to it is not.

What `accept_toy.py` exercises. One fold over Z_P[X]/(X^8+1). The digest through preview and commit. The E0 derivation with fallback. The row algebra. The four norm conventions. Negative controls.

What it does not exercise.
- Multi-level chaining, where T_{h+1} = F_h feeds a successor commitment.
- The lift route and packing at L0 and L1.
- The wide asymmetric window at L2, and b_z < b⋆.
- The tensor reduction and the terminal.
- Root restart across phases (P1).
- The real sponge, codec and plan, and the C1 parameters.
- Independence of prover and verifier. Both are by one author and share helpers and the Fiat-Shamir chain.

The toy is evidence that the row algebra and the convention are consistent. It is not evidence for the composed protocol.

---

## 6. NOT CHECKED

1. ε_int term by term against (188) to (194). I checked only that the dominant terms give the right order.
2. V2 and HR numerics (π_3, the odd bound).
3. The Lean file.
4. Planner SIS bits and the proof size.
5. The paper's Appendix E proofs.
6. The honest H_FS counts 2^41.614 and 2^42.022.
7. The full planner patch.
8. L2 to L5, L7 to L10 and L13 in code.
9. Pool rule for messages longer than 64 elements.

---

## 7. Overall assessment (check 7)

Solid.
- The row algebra of Theorem 3.10. It is exact integer arithmetic and I reproduced it.
- Proposition G1.4. It follows from the wording of Theorem 10.17, which is unusually explicit about auxiliary oracles.
- Section 6.3. Paper and code agree.
- The ε arithmetic, given its inputs.

Plausible, resting on code reading or quoted numbers.
- B = 0.4515. Twelve cited rows, several never rerun (G3), two with unlisted inputs (G2).
- N_d (G1).
- L1 to L14. They describe an unedited code base. The edit is on paper.

What a careful cryptographer pushes back on first.
- The headline 2^−129. It equals M_0·2^−161 at the plan limit. The margin is 0.517·2^−161, and with M_0 = 2^32 in place of 2^32 − 1 the sum exceeds 2^−129 [measured]. The claim is true but its value is an artifact of a u32 limit, not of the protocol. The honest figure is "below 2^−129, and 2^−141 if M_0 ≤ 2^20 were established".
- The (50, 2^64) profile next to the paper's 128-bit target (Section 3).
- The independence of three Keccak-based oracles (G4).
- The k = 0 and k = 2 claim (W1), because it is checkable in one line and is wrong.

What I would not sign.
- "k = 0 and k = 2 are unsound" as written.
- "ε_coll ≤ 2^−173" without the missing count.
- "measured at revision 999b59f0" for the planner figures without naming the patch.
- Any sentence that presents the result as verified on the composed protocol. It is a paper proof relative to the paper's theorems, code-reading premises and a one-fold toy.

Verdicts.
- **completeness-final.md.** Theorems 3.10 and 8.1 follow from the stated premises except for the named gaps. G1 is an unproved count with five bits of slack. G2 and G3 sit inside the cited set C. W2 is a display error to correct before sending.
- **soundness-final.md.** Theorem F follows from its premises, which are the paper's quoted results and the model A1 to A3, for the chosen convention. The side claim W1 is wrong and should be removed or restated as a completeness and hypothesis-matching argument. G4 and G5 bound what the theorem means.
