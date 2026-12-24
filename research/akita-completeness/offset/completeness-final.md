# Completeness of the offset prover at the fp32 direct schedule, final version

**Verdict: PROVED under the listed premises.** For every admitted request, the honest prover P_256 of the edited scheme F′ at configuration C1 outputs a proof except with probability ε < 2^-129, and the verifier of F′ accepts every proof that P_256 outputs. The completeness error is therefore below 2^-129 (Theorem 8.1).

**Specification.** F′ is the edited protocol of [soundness-final.md](soundness-final.md), Sections 1 and 2 (E0 to E5, R1 to R10, PROTOCOL_VERSION 9, declared profile (λ_FS, Q_max) = (50, 2^64)). This note proves completeness for exactly that text, with the three derivation points it fixes. The opening-side offsets (u_e, u_H1, u_H2) are keyed at E_h, the side digest after the last absorb before v_pub^(h). The response offsets o^(h) are keyed at F_h, the side digest after fold h's accepted proof-of-work nonce. The successor offsets (u_t, u_F1, u_F2) of C_{W,h+1} are keyed at T_{h+1} = F_h. The norm check is its R7 and Section 6.1.

**Premises.** These are the only inputs that are not proved in this note or in its two appendices.
- **M (model).** H_FS, H_setup, the terminal digest oracle H_o, H_dig (SHA3-256 under T_DIG) and H_off (SHAKE256 under T_OFF) are independent random oracles (soundness-final.md A1 and A2). The request is chosen without oracle access (soundness.md flag F3). The two ways the concrete derivation departs from ideal offsets are charged in ε, not assumed away (Lemma 1.1).
- **L (layout).** Fourteen facts about where the code puts cells and in what order it reads them, at Akita revision 999b59f0 (Section 4, L1 to L14).
- **K (codec, plan and proof of work).** Four facts read from the same revision and from jolt-transcript 25d87ba (Section 1.2, K1 to K4).
- **C (cited results).** Named constants and theorems used as stated in their sources (Section 1.3). The honest digest count N_d ≤ 2^42 (soundness-final.md 5.3) is new in this version.

**What the specification needed.** No verifier check fails for the honest prover under soundness-final.md as written. Four points were implicit and are fixed here in writing (Sections 2.3 and 2.4).
1. **Terminal admission includes the encoding test.** At T an attempt is admitted only if z_T passes the decoder's bounds (16-bit fit, payload at most 24,576 bytes) and the cap. This is the paper's rule (line 3761) and the code's probe (`fold_grind.rs:100-135`).
2. **Restart from a saved state.** Each root phase of P_256 starts from a copy of the prover state after Y_0, and each in-stage attempt runs on a detached preview. Without this the proof carries discarded messages and the verifier rejects (`accept_toy.log`, 7 of 7).
3. **A preview carries the side digest.** `FoldPreview::new` builds a fresh channel and copies only the sponge (`proof_stream.rs:956-975`). Under F′ it must also copy the live digest d. `FoldWork::commit` must install the preview's d together with its sponge. Its own empty absorb (`proof_stream.rs:945-949`) must not be left in the live d. A commit that installs only the sponge rejects every honest proof (`accept_toy.log`, 20 of 20).
4. **Only the accepted counter enters d.** soundness-final.md E0 already says that an unaccepted proof-of-work candidate does not change d. The point is load-bearing. A prover whose digest absorbs every tried counter is rejected whenever the kept counter is not the first one tried (`accept_toy.log`, 18 of 18).

Convention N is soundness-final.md R7. The binding (92) and P_bind stay unshifted, the prover sends the unshifted z̃_a(r_virt), and the leaf of (90′) subtracts õ(r_virt) on plane 0 only. R7's shifted per-claim bound, R8 (admit and decompose y) and the reduced offset target on the quotient-free route are load-bearing. Dropping any one rejects honest proofs (Sections 3.3, 3.5 and 3.7).

**Numbers.**
- **Configuration C1.** Caps L4 776,026,197, L5 1,603,011,704 (published ×1.1, key 2^44), T 1,135,350,370. The planner prints 73,231 bytes, the published count, and a schedule minimum of 169.070 MSIS bits [measured, `completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv`]. F′ adds 0 proof bytes, because every offset is recomputed and none is sent (R2).
- **Policy.** N = 256 root phases. Each of L1 to T tries up to 4,096 nonces and keeps the first admitted.
- **Bound.** ε = B^256 + ε_pow + ε_F + ε_samp + ε_coll, with these terms.
  - B ≤ 0.451487605665, so B^256 ≤ 2^-293.694.
  - ε_pow ≤ 6,419,200·e^-128 = 2^-162.051.
  - ε_F ≤ (2^32 − 1)·2^-161.
  - ε_samp ≤ 91,652,480·(99/2^32)^8 = 2^-176.515, the capped Z_q sampler.
  - ε_coll ≤ N_d²/2^257 ≤ 2^-173, digest collisions.

  Their sum is below 2^-129 [proved, `completeness-final/final.log` part G, 80-digit decimal with upward factors]. The 2^-129 bound holds for every N_d ≤ 2^47.
- **Why this is smaller than version 2.** Version 2 charged a pre-root tensor-factor event, 94/q^4 = 2^-121.445. That event cannot happen before the root loop (Section 6.3). It stays inside the per-chain term δ.
- **With an unestablished tighter count.** If at most 2^20 field messages precede the root loop, as version 2 assumed, then ε < 2^-140.999.

Research note, 24 December 2026. It completes [completeness-v2.md](completeness-v2.md) (appendix V2) and [hr.md](hr.md) (appendix HR). Those two notes carry the abort bound. This note proves acceptance, closes the referee findings against version 2, aligns the abort bound with the offset derivation of soundness-final.md, and states the final theorem. Nothing here changes an implementation. F′ is not implemented. Every code fact is about the unedited revision whose parts F′ inherits.

**Labels.**
- **proved here.** Proved in this note, with exact arithmetic in `completeness-final/final.py` where numbers enter.
- **proved in V2, HR or a named note.** Proved there and used as stated.
- **cited.** A constant or theorem from a source, used as stated and not re-derived here.
- **read.** A code fact at 999b59f0 (or jolt-transcript 25d87ba). It belongs to premise L or K.
- **measured.** Output of a program run on the real code, such as the planner.
- **sampled.** A toy or simulation run. It is never a proof step.

No step of this note is argued. Paper line numbers refer to `refs/akita.txt`. Code paths are under `crates/` of `/tmp/akita-w2/akita` at 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719.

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

## 1. Model and premises

### 1.1 Model M

**M (the model of the theorem).** This is soundness-final.md A1 with A2 in its completeness form.
- **Oracles.** H_FS gives challenges and proof-of-work hashes. Its keys encode the full absorbed message prefix and a tag, and a proof-of-work input also encodes its counter. H_setup gives the setup, and H_o gives the terminal digests of Lemma 10.47, which only deterministic checks read. H_dig is SHA3-256 on inputs T_DIG ‖ d ‖ LE64(|m|) ‖ m, and H_off is SHAKE256 on inputs T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j) (soundness-final.md E0). The five are independent uniformly random functions, with H_off returning an unbounded byte stream. H_dig and H_off are never absorbed and never programmed (R2).
- **Request.** An admitted request is a true opening statement for the schedule (a root commitment to a 30-variable multilinear polynomial over F_q, a point and the claimed value) with its honest witness, passing the structural admission of the schedule (cited, `ledger.md` lines 70 to 78). It and any prover coins are independent of the oracles.
- **Lazy sampling.** Equivalently, each new oracle input receives a fresh uniform answer, independent of all answers at other inputs. Every freshness statement below is this fact applied to inputs that no earlier query used.

**M\* (the model of the abort analysis).** M\* is M with two changes.
- H_off is keyed by the full absorbed prefix π_s of the site's key instead of by its digest d_s. So its input is (π_s, ℓ_s, j).
- A Z_q offset whose 8 words are all at least q takes, instead of the eighth word mod q, the entry of an independent uniform table indexed by (prefix, site, coordinate).

Then every Z_q offset is exactly uniform (`final.log` part F) and every window offset is exactly uniform (part A). Offsets at distinct (prefix, site, coordinate) are independent of each other and of H_FS. M\* is the model of completeness.md 2.2, which V2, HR and Lemma 5.3′ use. Lemma 1.1 transfers their bound to M.

### 1.2 Premise K, codec, plan and proof of work [read]

- **K1 (field challenge codec).** A field challenge message of `len` elements of E = F_{q^4} squeezes a pool of B = 4·len + k four-byte candidates, rounded up to whole words. Each candidate is masked to 32 bits and accepted when below q, so it is rejected with probability ρ = 99/2^32 ≤ 2^-25. The pool size takes the least k with (k + 1)(R − L) ≥ 161, where R = 25 and L = ⌈log2(4·len + k)⌉. A message larger than 2^24 bytes is refused (jolt-transcript `src/challenge.rs:1-12, 55-80, 149-187, 365-372`). Failure aborts the prover and rejects on the verifier (akita-transcript `src/proof_stream.rs:800-835`, `src/proof_stream/channel.rs:93-99, 137-139`). Every field challenge message of this schedule has at most 64 elements. Its count is 1, a relation point or row-index variable count, an extension split-bit count, or the number of polynomials of an opening batch, which is 1 here because the direct schedule opens one request polynomial and then one recursive-witness group per level with no setup group (akita-verifier `src/stages/ring_switch.rs:172-183`; akita-types `src/eor_sites.rs:68-87`, `src/opening_claims.rs:276-285`; akita-params `src/layout/opening_layout.rs:129-134`). F′ adds no field challenge message, because its offsets come from H_off.
- **K2 (one plan entry per field message).** Every production field challenge is drawn by `grinded_ext_challenges` or `grinded_ext_challenge`. Each call consumes one plan entry through `grind_query` (akita-types `src/transcript_grinding/replay.rs:42-55, 116-129, 212-238`). The only other callers of `ext_challenge` are in `#[cfg(test)]` modules (akita-sumcheck `src/proof_stream.rs:346-347, 499, 641`; akita-transcript `src/proof_stream/tests.rs`). A plan has fewer than u32::MAX expanded entries (akita-params `src/transcript_grinding.rs:33-36, 855-861`), and the verifier requires the plan to be consumed exactly (`replay.rs:627-638`).
- **K3 (proof of work).** A search at target g ∈ [1, 57] tries counters 0, 1, ... below 2^(g+7). Each counter is absorbed, 8 check bytes are squeezed, and the counter passes when the low g bits are zero. The verifier reads a counter of width g + 7 and checks the same predicate (akita-transcript `src/grinding.rs:1-24`, `src/proof_stream.rs:985-1000`; `replay.rs:134-140, 559-576`; jolt-transcript `src/verifier.rs:100-121`).
- **K4 (attempt order and previews).** At a fold attempt the verifier absorbs the attempt nonce and checks its width (`replay.rs:589-595`, nonce width 12 bits from akita-params `src/transcript_grinding.rs:19-21`), checks the proof of work (`replay.rs:570-576`), squeezes one challenge message per group with no absorb (akita-verifier `src/fold/challenges.rs:13-41`), and then absorbs C_{W,h+1} (akita-verifier `src/fold/mod.rs:275-282`). The prover runs each candidate nonce on a `FoldPreview` that copies the live sponge and absorbs the nonce (`proof_stream.rs:956-975`). For the kept nonce, `FoldWork::commit` checks that the live sponge is the preview's starting sponge and installs the preview's sponge (`proof_stream.rs:918-950`). `FoldPreview::new` builds a fresh detached channel and copies only the sponge state into it, and `commit` makes one empty absorb on the live channel before replacing its sponge (`proof_stream.rs:945-949`, 960-969). The prover computes C_{W,h+1} only after acceptance (akita-prover `src/protocol/prove/fold/mod.rs:545-560`). Every nonempty proof message is absorbed once, and an empty one makes no absorb call (`proof_stream.rs:467-475`). The side digest of F′ is specification, not code (soundness-final.md E0).

### 1.3 Cited results C

Each is used exactly as stated in its source.
- **From the paper.** The gadget lift rule (lines 1381 to 1406), Lemma 3.4 (line 1542), Lemma 7.1(1) (line 3455), Lemma 7.3 (line 3506), Theorem 7.4(1) (lines 3551 to 3554), Theorem 5.1(2) (lines 2492 to 2496), Lemma 6.4 and Proposition 6.5 with their Appendix D.1 proofs (lines 3094 to 3101), and the honest identities named in the proof of Lemma 10.7 (lines 4493 to 4497).
- **Abort-bound inputs, through V2.** ρ_0, ρ_1 and the L2 row bound (`carry/argument.md`). g_k, the law on I and the second moment (31/128)·Id (`orbit.md` lines 12 to 16, `l5.md` lines 54 and 70, `ledger.md` line 157). The encoding charge and its offset port (`budget.encoding_bound`). The colex inclusion probabilities and fair independent signs (`range.md` H1 and H2). The witness compositions (soundness.md 1.5, `l5.md` Section 2, `schedule/referee/D_notes.md` item 2). The Rice cost formula of completeness.md Lemma 7.8 (`l5.md`). Archive B paths are relative to `work/akita-l3-column-marginal/research/akita-completeness/`.
- **The once-only proof-of-work sites.** 498 per root phase (completeness.md 2.6, from `ledger.md`, soundness-fprime.md U7).
- **The tensor-factor counts.** 22 + 20 + 18 + 17 + 17 = 94 over the five evaluation-trace receivers (`ledger.md` row Z). They enter only δ.
- **Planner outputs.** Caps, bytes and MSIS bits of C1 [measured].
- **Block length.** LimbGram block_len = 4,096 at L4 and L5 (`pricing/security_published.txt` lines 901 to 905 and 1112 to 1116, read by `soundness-fprime/sis_fprime.py`).
- **Offset counts.** The site lengths of soundness-final.md E1: 619,520 inner Z_q offsets and 245,760 response offsets per verification, from `soundness/cost.log`.
- **Digest count.** P_256 queries H_dig at N_d ≤ 2^42 distinct inputs (soundness-final.md 5.3). This note does not re-derive it. It proves only the part from the previews, 2·256·(1 + 6·4,096) = 12,583,424 steps (`final.log` part F). Theorem 8.1 keeps ε < 2^-129 for every N_d ≤ 2^47 (part G).

### 1.4 From the concrete derivation to ideal offsets [proved here]

**Lemma 1.1.** Let X be any event of the run of P_256 on an admitted request. Then

|Pr_M[X] − Pr_{M\*}[X]| ≤ ε_coll + ε_samp,  ε_coll := N_d²/2^257,  ε_samp := D·(99/2^32)^8,

where D = 91,652,480 bounds the number of Z_q offsets that P_256 derives. Numerically, ε_coll ≤ 2^-173 at N_d ≤ 2^42 and ε_samp ≤ 2^-176.515 (`final.log` part F).

*Proof.* The proof passes through one intermediate model, M_1. It is M with H_off keyed by (π_s, ℓ_s, j) and with the capped sampler kept.

1. **M to M_1.** Let Coll be the event that two distinct H_dig inputs queried by P_256 receive the same answer.
   - Off Coll, the map from absorbed prefixes to d is injective on the prefixes that P_256 processes. The induction is on the total length of two prefixes π ≠ π′. If both are empty they are equal. If exactly one is empty, its digest is the answer at the 32-byte input T_DIG, while the other's comes from an input of at least 72 bytes. So the two inputs differ, and the answers differ off Coll. Otherwise the inputs T_DIG ‖ d(π⁻) ‖ LE64(|m|) ‖ m and T_DIG ‖ d(π′⁻) ‖ LE64(|m′|) ‖ m′ are equal only if m = m′ and d(π⁻) = d(π′⁻), because d has a fixed 32 bytes and the length field frames m. By induction that forces π⁻ = π′⁻ and so π = π′. Hence the inputs differ, and off Coll the answers differ.
   - The H_off input T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j) has fixed length 84 bytes, so it determines (d_s, ℓ_s, j). Off Coll it therefore determines (π_s, ℓ_s, j). So M and M_1 answer every H_off query of P_256 by the same lazy-sampling rule until Coll occurs. The two runs are identical until Coll, and Coll is defined by the same H_dig answers in both, so it has the same probability in both and |Pr_M[X] − Pr_{M_1}[X]| ≤ Pr[Coll].
   - P_256 makes at most N_d distinct H_dig queries, so Pr[Coll] ≤ C(N_d, 2)/2^256 ≤ N_d²/2^257.
2. **M_1 to M\*.** In M_1, each Z_q offset reads up to 8 words of a stream at a fresh input, at positions no earlier offset read. So its words are independent and uniform given the past. A repeated derivation of the same (prefix, site, coordinate) returns the same value in M_1 and in M\*, so it is counted once.
   - Let Fb be the event that some offset of P_256 finds all 8 of its words at least q. The models M_1 and M\* read the same words and agree on every offset until Fb. Each offset falls back with probability exactly ρ^8 = (99/2^32)^8 given the past.
   - P_256 derives at most D Z_q offsets. E_0's 262,528 are derived once in Y_0. In each of the 256 root phases, E_1 to E_5 are derived once each, and T_1 to T_5 only for the kept attempt, because C_{W,h+1} is computed only after acceptance (K4). That is 356,992 per phase (soundness-final.md E1; `final.log` part F). So Pr[Fb] ≤ D·ρ^8.
   - The window offsets read one byte each and never fall back.
3. The two differences add. □

**Consequence.** Every probability bound proved in M\* holds in M after adding ε_coll + ε_samp. In particular the digit laws D1 to D3 (Lean, `offset/lean/OffsetDigits.lean`) assume an exactly uniform Z_q offset, which holds in M\*. In M one capped draw is within ρ^8·(q − 99)/q < 2^-202.965 of uniform in total variation (`final.log` part F), and the whole run of P_256 is within ε_samp. Theorem 3.10 needs neither model, because it holds for every oracle table, including tables with digest collisions and fallbacks.

## 2. The protocol, the admission predicate and the policy

### 2.1 F′ by reference

F′ is variant Q plus response offsets. Every edited row is listed in Section 3.4.

The normative text is soundness-final.md Sections 1 and 2. It replaces soundness.md and soundness-fprime.md for the direct schedule. The table names the parts this note uses.

| Part | Specification | Source in soundness-final.md |
|---|---|---|
| Side digest d | SHA3-256 under T_DIG over every absorbed message, with length framing; squeezes, challenge values, unaccepted proof-of-work candidates and the 8 check bytes do not change it; cloning the transcript clones d | E0 |
| Offset streams | X_{s,j} = SHAKE256(T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j)), chunk j = ⌊i/4096⌋ | E0 |
| Samplers | windows by one byte each, exactly uniform; Z_q by the first of 8 words below q, else the eighth word mod q | E0 |
| Keys | E_h after the last absorb before v_pub^(h); F_h after fold h's accepted proof-of-work nonce; T_{h+1} = F_h | E1 |
| Sites | inner u_t, u_F1, u_F2 (T_h), u_e, u_H1, u_H2 (E_h); response o^(h) at L2 to L5 in W_2 = [−136, 119], W_3 = [−16, 15], W_4 = W_5 = [−32, 31] | E1 table |
| Prover | decompose the shifted values; commit the digits ŷ of y = z + o^(h); admit on y with no dropped carry | E2, R8 |
| Rows | (104′), (104″), (105′), (106′), (47′), (48), (102′), (103″), (100′), (101′); the response read is z = G_{b_z}ŷ − o^(h) at L2 to L5 | E3 |
| Ring reduction | lift route with unreduced offset products; quotient-free route with reduced κ kernels for the inner offsets | E3 |
| Stage 2 and norm | realization (b), (125′); the norm check (81′) to (93′) | E4, 6.1 |
| Requirements | R1 to R10 | Section 2 |
| Verifier constants | B′_0 = 63, B′_1 = 32, block_len 4,096; schedule digest binds the profile, caps, P_256, (50, 2^64); PROTOCOL_VERSION 9, tags v9 | E5, R10 |
| Method per level | coefficient packing at h ∈ {0, 1} (quotient lift); evaluation trace at h ≥ 2 and T (quotient-free) | Section 0; paper (127), line 3714 |

T, L0 and L1 carry no response offset. T carries no variant Q offset either (R1).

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
(R7)   reject unless |p̄′_{t,a,a′}| ≤ |I_t|·B′_a·B′_{a′}   (E5, at stages/physical_l2_norm.rs:182-197)
(88′)  E_resp = Σ_t ( Σ_a b^{2a} p̄′_{t,a,a} + 2 Σ_{a<a′} b^{a+a′} p̄′_{t,a,a′} )
(90′)  P′_norm(x) := Σ_{t,a≤a′} ζ_pair^{idx(t,a,a′)} 1_{I_t}(x) z̃′_a(x) z̃′_{a′}(x),  C′_norm := Σ ζ_pair^{idx} p′_{t,a,a′}
         one sum-check of Σ_x (P_rng(x) + ζ_norm P′_norm(x)) = C_rng + ζ_norm C′_norm, ending at r_v
         P → V: s_claim = s̃(r_v) and ẑ_a := z̃_a(r_v) for a < δ_f   (unshifted planes)
         V uses z̃′_0(r_v) := ẑ_0 − õ(r_v), z̃′_a(r_v) := ẑ_a for a ≥ 1, with õ(r_v) = Σ_{u∈[N_A]} eq̃(r_v,u) o_u
(92)   Σ_a η^{a+1} ẑ_a = Σ_{u∈[N_A]} Σ_a η^{a+1} eq̃(r_v,u) w(π(u,a))     (the paper's (92), unchanged)
(93′)  Σ_x (P′_base(x) + P_bind(x)) = C_base + C_bind;  P_bind(x) := m_bind(x)·w(x), m_bind(π(u,a)) := η^{a+1} eq̃(r_v,u),
         C_bind := Σ_a η^{a+1} ẑ_a, both unchanged;  P′_base from (125′)
(125′) g(x) := m_τ(x)(w̃(x) − ũ(x)) + m_bind(x) w̃(x) + γ(eq̃(r_v,x) + ζ_bin eq̃_Ibin(r_v,x)) w̃(x)(w̃(x)+1)
         claim V^Q + C_bind + γ·s_claim;  ū(π(u,0)) := o_u at plane-0 response cells, 0 elsewhere
         last round at r_2:  (v_W − ũ(r_2))·m_τ1(r_2) + (γ eq̃(r_v,r_2) + ζ_bin eq̃_Ibin(r_v,r_2))·v_W(v_W + 1) + v_W·m_bind(r_2)
```

Without the binding (at L2 and L3), C_bind and m_bind are absent and (125′) is soundness-final's (125′) as printed in E4.

- **Why N is sound.** soundness-final.md Proposition G3 (6.2) proves it. (92) ties ẑ_a to the committed planes, the leaf evaluates the planes of z′ = Gŷ − o, and so the check certifies ‖Gŷ − o‖², the response that the rows read (R5).
- **The alternative S** is the second row of soundness-final 6.4. There the binding is shifted and the prover sends ẑ_0 − õ(r_v), which the leaf uses as is. It is equally sound, and equally complete (`accept_toy.log`, 20 of 20 accepted). F′ fixes N.
- **The mixtures fail.** These are the k = 2 and k = 0 rows of soundness-final 6.4, seen from the completeness side. A verifier that shifts the whole linear term while the leaf subtracts õ, a verifier that subtracts õ from an already shifted evaluation, and a leaf that omits õ each reject every honest proof (`accept_toy.log`, 20 of 20 each).

### 2.3 Definition A (admission)

A fold attempt at stage h ∈ {L0, ..., L5} is admitted when all of the following hold.
- (A1) Its proof-of-work search finds a counter. A failed search is not a rejection. It aborts P_256.
- (A2) Every fold-challenge sampler of the attempt succeeds.
- (A3) Every coordinate of the tested value lies in [−M, T] of (147) (lines 4419 to 4422) for the stage's response base and depth. The tested value is z_h at L0 and L1, and y_h = z_h + o^(h) at L2 to L5.
- (A4) At L4 and L5, ‖z_h‖² ≤ S_max,h.

A terminal attempt is admitted when (A1) and (A2) hold and the following two conditions hold.
- (T1) Every coordinate of z_T fits i16 (and the z_linf_cap when the schedule sets one), and the canonical Rice payload of z_T has at most 24,576 bytes.
- (T2) ‖z_T‖² ≤ cap_T.

This is Definition 10.5 (lines 4433 to 4441) with F′'s tested value, and the terminal rule of line 3761. The intervals are those of completeness.md 2.1. Every predicate reads only the stage input S_h and the attempt's own answers.

### 2.4 Policy P_256

```
compute everything before fold 0's first attempt once; save the full prover state Σ_0   (history Y_0)
for n in 0 .. 255:                                              (root phase n)
    restore Σ_0
    run the fold-0 attempt with nonce n; if not admitted, continue
    for stage in L1, L2, L3, L4, L5, T:
        for k in 0 .. 4095: run attempt k on a detached preview; keep the first admitted
        if none is admitted, continue with the next n
        commit the kept attempt to the live state and continue the stage
    if a tensor factor is zero or a field pool runs out, continue with the next n
    output the live argument string
abort
any proof-of-work search failure: abort
any field pool failure during Y_0: abort
```

- **P1 (restart).** Σ_0 is the transcript sponge, the side digest d, the argument string and the plan cursor after Y_0. Restoring it discards every message of the failed phase.
- **P2 (previews).** An attempt runs on a copy of the live sponge and of the live d (K4, E0). The preview absorbs the attempt nonce and then the accepted proof-of-work counter into both. Tried counters that fail are absorbed only on discarded copies. A rejected attempt leaves the live state unchanged. For the kept attempt, `FoldWork::commit` installs the preview's sponge and the preview's d. The empty absorb that `commit` makes on the live channel is overwritten with them.
- **P3 (output).** The output is the live argument string of the completed phase. It holds Y_0's messages and, for every stage, only the kept attempt's messages.

This is V2's policy (completeness-v2.md Section 3) with P1 to P3 stated. The counts are unchanged, 6,291,712 fold attempts and 6,419,200 proof-of-work searches.

### 2.5 Configuration C1

Rows of `completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv` [measured].

| Level | Method | Fold blocks × positions | Response base × depth | Admitted interval | Opening base × depth | Route | Cap |
|---|---|---|---|---|---|---|---|
| L0 | packing, lift | | 2^3 × 6 | [−149796, 112347] | 2^3 × 11 | | |
| L1 | packing, lift | | 2^4 × 3 | [−2184, 1911] | 2^4 × 8 | | |
| L2 | trace, quotient-free | 30 × 1024 | 2^4 × 3 | [−2184, 1911] | 2^4 × 8 | ℓ∞ | |
| L3 | trace, quotient-free | 12 × 512 | 2^5 × 2 | [−528, 495] | 2^5 × 7 | ℓ∞ | |
| L4 | trace, quotient-free | 8 × 256 | 2^6 × 2 | [−2080, 2015] | 2^6 × 6 | ℓ2, LimbGram | 776,026,197 |
| L5 | trace, quotient-free | 7 × 128 | 2^6 × 2 | [−2080, 2015] | 2^6 × 6 | ℓ2, LimbGram | 1,603,011,704 |
| T | terminal, clear | 5 × 128 | | 16,384 coordinates, Rice low bits 8, payload ≤ 24,576 bytes | | ℓ2 | 1,135,350,370 |

Bytes 73,231. MSIS bits 169.070 at folds 0 to 2, 173.840 at fold 3, 195.835 at fold 4 and at T. The schedule has no offloaded edge (`recursive_stage3 = [0, 0, 0, 0, 0]`).

## 3. Acceptance (Task 1)

Fix the oracles and an admitted request. Suppose P_256 outputs a proof π. Then root phase n completed for some n < 256. Every stage kept an admitted attempt, no proof-of-work search failed, no field pool ran out, and no tensor factor was zero. Write w^(h+1) for the successor witness of fold h in that phase.

### 3.1 Sum-check completeness [proved here]

**Lemma 3.1.** Let g be a polynomial on E^μ of degree at most ℓ in each variable and T = Σ_{x∈{0,1}^μ} g(x). The honest prover of Figure 2 makes every round check and the final check pass, for every challenge sequence.

*Proof.* The round-j message is s_j(X) := Σ_{x_{>j}} g(r_{<j}, X, x_{>j}). It has degree at most ℓ. s_1(0) + s_1(1) = T, and s_j(0) + s_j(1) = s_{j−1}(r_{j−1}) by definition. The last claim is s_μ(r_μ) = g(r). Any message format that encodes s_j (standard or compressed) passes the same checks. □

Every sum-check below is applied to a polynomial assembled from multilinear tables. Its final check compares the last claim with g(r) computed from the tables' values at r. Those values are either public, computed by the verifier, or sent by the prover as the true values. So each final check holds once the claimed sum is the true sum.

### 3.2 Transcript and offset agreement [proved here, from K4 and P1 to P3]

**Lemma 3.2.** V reads from π exactly the messages that P's live channel absorbed in phase n, in the same order. After each message, V's sponge state equals P's live sponge state, and V's side digest d equals P's live d. Every challenge, every inner offset and every response offset that V computes equals the value P used.

*Proof.*
- By P1 the live channel of phase n starts from Σ_0, sponge and d together. Its argument string is Y_0's messages followed by phase n's live messages.
- By P2 and K4 a rejected attempt never touches the live sponge or the live d. For the kept attempt, `FoldWork::commit` checks the live fingerprint and installs the preview's sponge and d. The preview's sponge holds the kept nonce word, the accepted counter and its 8 check bytes on top of the live sponge. Its d holds two steps on top of the live d, the nonce word and the accepted counter, because a squeeze and a failed counter do not change d (E0). So after commit the live pair (sponge, d) is that of a channel that absorbed the live prefix, the kept nonce and the accepted counter.
- By P3, π is that argument string. V replays the same plan (K2) and absorbs the same messages, so the sponges agree by induction on messages. V updates d on exactly the same absorbs with the same word-aligned bytes. It absorbs the nonce word and the counter it reads, and every other message it reads or recomputes. So the digests agree by the same induction.
- H_FS answers are functions of the sponge state and a tag. Each offset of site s is a fixed function of d_s and the site tag ℓ_s (E0). The key d_s sits at the same message position on both sides. For E_h it follows the last absorb before v_pub^(h), and for F_h = T_{h+1} it follows fold h's accepted counter (E1). The samplers are deterministic and total, and the schedule digest, which binds every tag, window and sampler, is the same on both sides (R4, R10). So V's offsets equal P's, whatever the oracle tables are.
- The admission of the kept attempt was evaluated on the preview, whose sponge and d equal the live ones after commit. So the challenges and the response offset that admission saw are the ones V recomputes. □

**Checks [sampled, `accept_toy.log`].** The toy keeps a SHA3-256 side digest and draws its offsets from SHAKE256 at the E0 keys. Three wrong provers are rejected. The first absorbs its rejected nonces into the live transcript (7 of 7 runs with a rejected attempt). The second commits the sponge but not d (20 of 20). The third lets its digest absorb every tried counter (18 of 18 runs whose kept counter is not the first tried).

### 3.3 Decompositions and carry conditions [proved here; numbers in `final.log` parts A and B]

**Lemma 3.3.** The following hold in the completed phase.
- (a) **Field digits.** Every opening or commitment digit vector t̂, ê is the balanced base-b decomposition with δ = ⌈log_b q⌉ digits of the lift x̃ of its Z_q value x, and G x̂ = x̃ ≡ x (mod q).
- (b) **Binary digits.** Every compression digit vector û_1, v̂_1, ξ_2 is the negative-binary decomposition with 32 digits in {−1, 0}, and G_{−2} x̂ ≡ x (mod q).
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
- (e) ŷ_0 ∈ [−32, 31] by (c), o ∈ [−32, 31], so |ŷ_0 − o| ≤ 63. Also |ŷ_1| ≤ 32. The block is 4,096 (C). The bound 4,096·63² = 16,257,024 is below ⌊q/2⌋ = 2,147,483,598 (`final.log` part B).
- (f) By (A4) and (c). The bit lengths are 30 and 31 (`final.log` part B).
- (g) By (d). □

**Check [sampled].** An attempt admitted on z with y out of range and the carry dropped is rejected at (88′) in 6 of 6 toy runs (`accept_toy.log`). This is the R8 hazard.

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
| (48) last chain row | where compressed | K_2 ξ_2 = p, unchanged | p is computed as K_2 ξ_2 | none |
| (100′) packing scalar row | L0, L1 | target v_root + Σ ω^(100) u^e | Σ_l b_l ê_{…,l,…} = e + u^e (mod q) | Lemma 3.3(a) |
| (101′) trace scalar row | L2 to L5 | target v̄_root + Σ ϑ θ ω_Tr(u^e) | as above | Lemma 3.3(a) |

The edit changes the witness values and the public targets. It changes no row's left side and no identity that Lemma 10.7 relies on. □

### 3.5 Ring reduction at α [proved here, relative to Lemma 7.1(1), Lemma 7.3 and Theorem 7.4(1)]

**Lemma 3.5.** For every α and every τ_1:
- (a) **Lift route (L0, L1).** The lifted rows hold over Z_q[X] with the honest quotients of the unmodified protocol. The offset targets enter unreduced, as c_i(α)·u_i(α).
- (b) **Quotient-free route (L2 to L5).** Σ_x m_τ(x)(w(x) − ū(x)) = V^Q, where V^Q is variant Q's batched target with reduced offset terms and ū is the plane-0 response offset of (125′).

*Proof.*
- (a) As polynomials of degree below d over Z_q, [G t̂_i](X) − u^t_i(X) = t_i(X), and likewise for ê and the chain images. So every unreduced product equals the unmodified one, and the unmodified quotient satisfies the lifted row (soundness.md 1.3, proved there). Lemma 7.1(1) then gives (116) for every α. The lifted residual has degree below 2d_max, the paper's bound (referee-soundness W2; soundness-final.md P4 and 8, W2).
- (b) By Lemma 7.3, ((f·g) mod X^d + 1)(α) = Σ_k g_k κ_{f,α}(k). Batching the rows of Lemma 3.4 with τ_1 gives Σ_x m_τ(x) w(x) + Σ_r τ_r (A o)_r(α) + τ_fold (aᵀ o)(α) = V^Q, with every product reduced. Theorem 7.4(1) (lines 3551 to 3554) is the unedited form of this step. Its hypotheses hold. The outgoing witness, the address maps, the public multipliers and the targets are fixed before α. Every offset a level-h row reads is keyed at E_h, F_{h−1} or F_h, and each key is a prefix of the stage input of c_h, which precedes α (R6; soundness-final.md P3(a)). Now the response enters only rows 1 and 2 of Figure 5 (U3, lines 3311 to 3334, verified in referee-soundness item 10 and soundness-final.md P4), and plane 0 carries weight b^0 = 1. So m_τ(π(u,0)) = −Σ_r τ_r κ_{A_{r,j},α}(k) − τ_fold κ_{a_j,α}(k) for u = (j, k), and Σ_x m_τ(x) ū(x) = −Σ_r τ_r (A o)_r(α) − τ_fold (aᵀ o)(α). Subtracting gives the claim. □

**Check [sampled].** The identity of (b) holds in 20 of 20 random toy instances with reduced kernels and fails in 20 of 20 with the unreduced A(α)o(α). A verifier with the unreduced target rejects 20 of 20 honest proofs (`accept_toy.log`). This is the A8 hazard.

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

### 3.8 Fused relation sum-check (125) merged with (93) [proved here]

**Lemma 3.8.** At L2 to L5 under realization (b), and at L0 and L1 on the lift route, the Stage 2 sum-check passes, including its final check with m_{τ1}(r_2) = m_local(r_2) + σ_S, and v_W = w̃^(h+1)(r_2).

*Proof.* The claim is V^Q + C_bind + γ·s_claim (C_bind only at L4 and L5). The true sum of g in (125′) is the sum of four parts.
- Σ_x m_τ(x)(w(x) − ū(x)) = V^Q, by Lemma 3.5(b).
- Σ_x m_bind(x) w(x) = C_bind, by (92) and Lemma 3.7.
- γ·Σ_x eq̃(r_v, x) w(x)(w(x) + 1) = γ·s_claim, by Lemma 3.6.
- γζ_bin·Σ_x eq̃_Ibin(r_v, x) w(x)(w(x) + 1) = 0, by Lemma 3.6.

So the claimed sum is the true sum, and Lemma 3.1 makes every round pass. At the end the verifier computes m_τ1(r_2) by the setup scan (126) and (132), since C1 has no offloaded edge. It computes ũ(r_2) in N_A multiply-accumulates, because ū is supported on the plane-0 sub-cube, and it computes m̃_bind(r_2), eq̃(r_v, r_2) and eq̃_Ibin(r_v, r_2) (Appendix C.2). The prover sends the true v_W. So the final check holds. The degree per variable is 3, unchanged, and σ_S and Stage 3 are unchanged (soundness-fprime.md 1.1). On the lift route there is no ū and no response offset. The same four parts hold with the lifted rows of Lemma 3.5(a). □

### 3.9 Tensor reduction, boundary opening and terminal [proved here]

**Lemma 3.9.**
- (a) **Tensor reduction.** At each evaluation-trace receiver (folds 2 to 5 and T), the column-partial check, the sum-check (54), the check θ_g ≠ 0 and the final value pass.
- (b) **Boundary opening.** After fold h < 5 the parties hold a true claim w̃^(h+1)(r_2) = v_W on C_{W,h+1}. After fold 5 the terminal holds the true inner state t_i = A_term s_i (with δ_t = H_o(t_{B−1}), the terminal digest oracle of Lemma 10.47) and the true claim on w^(6).
- (c) **Terminal.** The decoder accepts the payload, the cap check passes, the recomputed t_{B−1} and e_{B−1} hash to δ_t and δ_e, and (128), (129) and (130) hold.

*Proof.*
- (a) The incoming claim is true by (b) at the previous fold. The partials and the final products are the true values, so each check is an identity (Theorem 5.1 and Lemma 10.7), and Lemma 3.1 covers (54). θ_g ≠ 0 because the completed phase had no tensor-factor event. P_256 restarts on one.
- (b) v_W is the true evaluation (Lemma 3.8). At fold 5 the prover sends the true t_i.
- (c) By (T1), every coordinate fits i16 and the payload is within 24,576 bytes. The honest encoding is the canonical one that the decoder accepts (`tail_segments.rs:191-223`). By (T2), the cap check (`terminal/direct.rs:305-309`) passes. By Lemma 3.3(g), z_T is its own centered representative. (128) is Σ_i c_i t_i = Σ_i c_i A_term s_i = A_term z. (129) is Σ_i c_i e_i = a_termᵀ G z, by the same linearity. (130) holds because e_i are the true partials of the true reduced claim. In (131), every accepted fold challenge is a unit (line 3782), so the recomputed blocks are the true t_{B−1} and e_{B−1}, and they hash to the digests the prover sent. T has no offset of either kind, so the edit touches none of these identities. It changes only the values of the cells of w^(6) that the terminal opens. □

### 3.10 The acceptance theorem

**Theorem 3.10 (acceptance) [proved here, given L, K and the cited paper results].** Take C1, F′ as specified by soundness-final.md Sections 1 and 2 (whose R7 is convention N), and P_256 with P1 to P3. For every choice of the oracle tables H_FS, H_setup, H_o, H_dig and H_off, and every admitted request, if P_256 outputs π then the verifier of F′ accepts π.

*Proof.* The verifier's checks, in order, and the lemma that passes each one.

| Check | Where | Passes by |
|---|---|---|
| schedule digest, PROTOCOL_VERSION 9 and statement | first message | R4 and R10; both sides use one schedule, one profile (50, 2^64) and one version |
| offset recomputation | every site | V derives every offset from its own d at the E1 keys and reads none from π (R2); the values equal P's (Lemma 3.2) |
| tensor reduction: column partials, (54), θ_g ≠ 0, final value | folds 2 to 5, T | Lemma 3.9(a) |
| payload shapes (C_W, v_pub, partials) | every fold | the honest payload has the scheduled shape |
| attempt nonce width | every fold and T | the nonce is below 256 at L0 and below 4,096 elsewhere; both fit 12 bits (K4, `final.log` part C) |
| proof of work | every fold, T and the 498 once-only sites | the honest counter is the first passing one below 2^(g+7), and V checks the same predicate on the same state (K3, Lemma 3.2). V absorbs the counter it reads into d, as the preview did (E0, P2) |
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

**What the theorem does not need.** It needs no probability statement and no model. It holds for every oracle table, including tables with digest collisions and with Z_q fallbacks, because no check reads whether an offset is uniform or fresh. The probability enters only through the abort bound (Section 8).

**Toy check [sampled, `completeness-final/accept_toy.py`, `accept_toy.log`].** One F′ fold over Z_P[X]/(X^8 + 1) with P = 2^31 − 1 runs the protocol of this section end to end. It has response base 8 with 2 digits, offsets in [−4, 3], an A row block, a fold row, one negative-binary D path with its final row, the range leaf of degree 5 fused with the shifted norm claims, and the Stage 2 sum-check under (125′). Fiat-Shamir is a SHA-256 chain. The offsets follow E0 and E1. They use a SHA3-256 side digest of the absorbed messages only, SHAKE256 streams under a separate tag with site tags and chunk indices (16-coordinate chunks, so the derivation crosses chunks), the byte window sampler and the capped Z_q sampler. Each attempt runs on a detached preview that absorbs the attempt nonce and a 3-bit proof of work. The results are as follows.
- Conventions N and S accept 20 of 20 honest proofs.
- Realization (a) with the reduced target accepts 20 of 20 honest proofs.
- The Z_q sampler's word rejection rate is about 1/2 at P = 2^31 − 1, so the 8-word fallback fires. 4 of the 20 honest proofs used it, and all 4 were accepted.
- Every negative control is rejected in every run. The controls are the two G3 mixtures, the leaf without õ, the forgotten offset, the unreduced target, the dropped carry, a flipped t̂ digit, the prover that absorbs rejected nonces, the commit that installs the sponge without d, and the digest that absorbs every tried counter.
- The unshifted per-claim bound rejects 2 of 20 honest proofs.

The toy checks that the equations of this section are typed consistently. It proves nothing about C1.

## 4. Premise L in full (Task 3)

Each fact is read from code at 999b59f0. "Support" lists the independent checks. None of them is a proof. The dumps come from the un-offset prover, so they confirm layout and not offset semantics (referee-v2-b Section 3).

| # | Fact | Code | Used by | Support |
|---|---|---|---|---|
| L1 | **Fold kernel.** z_h[p] = Σ_{r<R_h} c_r·S_h[r·P_h + p] in R_q, rows = blocks, over the committed (packed) cells. (R_h, P_h) = (30, 1024), (12, 512), (8, 256), (7, 128), (5, 128) at L2, L3, L4, L5, T | cpu-backend `sources/poly_helpers/decompose_fold_partitioned.rs:412` (`element_partitioned_decompose_fold`); committed reads `witness.committed.unwrap_or(&witness.logical)` at `opaque/recursive/witness/recursive_kernels.rs:38, 71, 128` and `opaque/recursive/commit.rs:115-154` | every energy and range bound (V2 Sections 5 to 7, HR Sections 3 and 4), Lemma 3.3(d) | hr.md 2 (reading); referee-v2-a item 8 (reading of the fold file); referee-v2-b `layout_recover.log`: exact integer identity at every position on 6 dumps × 4 stages, masks ±1 of weight 31, both controls fail |
| L2 | **Packing map.** Committed cell = pack(logical) by `pack_tensor_base_lift_i8_digits`: 32 single coordinates at [0,16) ∪ [64,80) with ω = 1, and 48 pairs (x, x′) with x ∈ [16,64), x′ ∈ {x+96, x+64, x+32}, holding (a + b, b − a) with ω = 2. P Pᵀ is diagonal and Pᵀ P = diag(w), w_j = 1 if j ≡ 0 (mod 4) and 2 otherwise | types `field_reduction.rs:300-460`, function at line 362 | E(S) = Σ w d² (V2 2.4), the row laws of HR Lemma 3.2, Lemma 3.3(d) | completeness.md 2.4 and hr.md 2 (reading); referee-v2-a `independent.log` (own port); referee-v2-b `checks.log` (own matrix) and recovery succeeds only with committed = PK·logical; hr.md `dumpcheck`: committed = pack(logical) on 5,904, 1,972, 896 and 634 cells |
| L3 | **Overlap constant.** A_j = Σ_k w_k ω_{k−j} = 392 for all 128 shifts j | consequence of L2 | V2 Lemma 5.4, exact mean D = 31·392·(85/4)·4,688 | `v2.log`; referee-v2-a `independent.log`; referee-v2-b `checks.log` |
| L4 | **Response planes.** Response ring element n is stored as δ_f consecutive cells, cell n·δ_f + d holding digit d (low digit first), aligned by coefficient; in the witness index z_start + row·δ·128 + a·128 + coeff | cpu-backend `opaque/fold.rs:196` (`emit_z_planes`, lines 228-266), `opaque/witness_build/finalize.rs:769-790`; params `witness.rs:317-358`; `relation_range_image.rs:185-190, 238-246` | the map π of (81), the S_3 digit pattern, the S_5 even and odd split, Lemma 3.3(c) | hr.md 2, soundness-fprime.md 5.8 (reading); referee-v2-b: the recovery uses this map and any other map breaks the exact identity |
| L5 | **Field planes.** Each field ring element occupies δ_open consecutive cells, digit l at cell f·δ_open + l of the field region; all digits of one Z_q coefficient share its coefficient index; index ((sem·S + sub)·δ + digit)·D_role + coeff with S = 1 at L2 to L5 | types `proof/witness_emission.rs:37` (`emit_witness_e_planes`); params `witness.rs:1053-1107` | S_3 rows 6 to 10 ("digit e mod 8"), S_5 rows 4 to 6 (digit parity), field-cell laws | hr.md 2, soundness-fprime.md 5.8 (reading); referee-v2-b `cellkinds.log` |
| L6 | **Field decomposition window.** x̃ = x if x ≤ T else x − q, T = min(T_δ, ⌊q/2⌋), then δ = ⌈log_b q⌉ balanced digits | algebra `ring/cyclotomic/decomposition.rs:16-32`; `budget.field_range` (budget.py lines 190 to 195) | field-digit laws (`budget.field_stats`), Lemma 3.3(a) | `final.log` part A: code threshold = paper threshold (line 1403) for bases 8, 16, 32, 64 and 2 |
| L7 | **S_3 layout** (12 × 512, cell 512r + e). Response [0, 3072): rows 0 to 5, digit (2r + e) mod 3 of y_2 element ⌊(512r + e)/3⌋. Field [3072, 5712): rows 6 to 10 at digit e mod 8, and row 11 for e < 80. Binary [5712, 5904): row 11 for 80 ≤ e < 272. Zero [5904, 6144) | L4, L5 and L13 | HR π_3 (Section 3), V2 Lemma 5.4 Steps 4 and 5 | referee-v2-b `cellkinds.log` on 4 dumps; hr.md `dumpcheck` (cells 0 to 59) |
| L8 | **S_4 layout** (8 × 256). Response [0, 1024), cell 2n + d holding digit d of y_3 element n. Field [1024, 1780), 108 elements × 7 digits. Binary [1780, 1972). Zero [1972, 2048) | L4, L5 and L13 | the encoding charge ε(E\*_4), μ_F and the S_4 field-cell energy of V2 Lemma 5.4 | referee-v2-b `cellkinds.log` |
| L9 | **S_5 layout** (7 × 128). Response [0, 512): even p, rows 0 to 3, low digits of y_4; odd p, rows 0 to 3, top digits of element m = 64r + (p − 1)/2. Field [512, 896): rows 4 to 6, digits {0, 2, 4} at even p and {1, 3, 5} at odd p | L4, L5 and L13 | HR Lemmas 4.1 and 4.2 (even and odd), V2 7.4 | referee-v2-b `cellkinds.log`; hr.md 2 |
| L10 | **S_T layout** (5 × 128). Response [0, 256), field [256, 634), zero [634, 640) | L4, L5 and L13 | V2 7.6 and 7.7, completeness.md Lemma 7.8 | referee-v2-b `cellkinds.log` |
| L11 | **Row masks.** Within one attempt the R_h masks of a group are decoded from disjoint bit ranges [cK, (c+1)K) of one squeezed message, so they are independent under M. At L1 to T each mask has exactly 31 nonzero entries, all ±1 (planner `chal=pm1:31,pm2:0`). At L0 it has 31 entries ±1 and 10 entries ±2 (`chal=pm1:31,pm2:10`), and ρ_0 is cited for that law. The laws are cited: colex of the first 2^98 ranks (2^87 at L0) with fair independent signs at L0 to L3; uniform on the acceptance set, with G_h, g_k and (31/128)·Id at L4, L5 and T | verifier `fold/challenges.rs:13-41`; types `proof/fold_challenges.rs:41-82`; transcript `proof_stream.rs:45-50` | the Markov identity E‖z‖² = 31·E(S) (completeness.md 2.3), every mask-law step | `range.md` H1 and H2, `orbit.md` (cited); referee-v2-b `masks_opnorm.log` (L4, L5 operator norms ≤ 12.97 < 13) and `masks_colex.log` (L2, L3 ranks below 2^98) |
| L12 | **Order of messages and draws.** Within level h the order is ṽ (L2 to L5), v_pub^(h), ϑ, and then the attempts. Within an attempt it is the nonce, the proof of work, one challenge message per group with nothing absorbed in between, and then C_{W,h+1} (K4). So E_h and T_h = F_{h−1} of soundness-final.md E1 precede every attempt of fold h, and F_h closes each attempt's prefix before c_h | prover `protocol/ring_relation.rs:225-345` then `fold_grind::sample_multi_group_fold_decompose_witnesses`; verifier `fold/challenges.rs:24-38`, `fold/mod.rs:110-119, 275-282`, `transcript_grinding/replay.rs:570-600`; K4 locations | V2 Lemma 5.2 (freshness), R6, Lemma 5.3′ (Φ precedes the attempts), Lemma 3.2 | referee-v2-a item 3 (reading); soundness-final.md E1 and P3(a) (reading) |
| L13 | **Witness compositions.** S_3: 393,216 response digits, 337,920 field digits, 24,576 binary digits. S_4: 131,072, 96,768, 24,576. S_5: 65,536, 49,152, 0. S_T: 32,768, 48,384, 0. No un-offset non-response digits from S_3 on | soundness.md 1.5 and `cost.log`; `l5.md` Section 2 | L7 to L10, every energy mean | completeness.md 2.4 table (cited); referee-v2-b `cellkinds.log` (cell counts) |
| L14 | **Terminal encoding.** The decoder refuses a payload over z_payload_bytes = 24,576, values beyond the z_linf_cap or i16, and noncanonical padding; the cap check reads the decoded values; the prover's admission probe tests the same bounds; the Rice cost per coordinate is cited from `l5.md` | types `proof/tail_segments.rs:191-223`; verifier `terminal/direct.rs:305-309`; prover `protocol/fold_grind.rs:100-135` | Definition A (T1, T2), completeness.md Lemma 7.8, V2 7.7, Lemma 3.9(c) | reading only; the Rice formula is cited and was not re-checked by either referee |

L is deterministic. It says where cells sit, what they weigh and in what order draws happen. It contains no probability statement about a witness (referee-v2-a item 8).

## 5. Lemma 5.3′, the first admitted attempt (closes W3)

V2's Lemma 5.3 conditions on a σ-algebra 𝒜 that fixes the field cells of S_{h+1}, but its uses average over those cells (referee-v2-a W3). The missing step is a Fubini exchange. The statement below replaces Lemma 5.3 and its ratio form.

**Setting.** Fix n, a 𝒢-history and a retry stage h ∈ {L4, L5, T}.
- 𝒜_h is the σ-algebra of 𝒢 and of the answers that chain_n queries before S_h is fixed. S_h is 𝒜_h-measurable.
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

**Ratio form** [proved here]. Let A′_h ⊇ adm be the event that the attempt passes every test that does not read o^(h), namely the pool and the cap. Under Λ given A′_h, o^(h) is still uniform (completeness.md Lemma 6.4). Since (1 − (1 − p)^K)/p ≤ 1/p and f̄ ≥ 0,

E[f(ω_{k\*}, Φ)·1{k\* exists} | 𝒜_h] ≤ (Λ(A′_h)/p)·E_Λ[f̄ | A′_h] ≤ (Λ(A′_h)/p)·sup_{masks} E_{o,Φ}[f | A′_h, S_h, masks].

The last expectation averages over o^(h) and over Φ, which includes the field cells of S_{h+1}. That is exactly what tail_5, even and tail_T compute (V2 7.4 and 7.6). So V2's uses at its lines 304 to 312 and 321 to 324 hold as written, with this lemma in place of V2's Lemma 5.3.

**The odd L5 term without the ratio** [proved here]. Take f = π^odd(S_5). For every admitted ω, the top cells satisfy the cap and legality, and HR Lemma 4.2 bounds the average over the odd field rows (a part of Φ) and over the L5 attempt by odd(cap_L4). So f̄(ω) ≤ odd(cap_L4) on adm, and Lemma 5.3′ gives E[π^odd(selected S_5)·1{k\* exists} | 𝒜_4] ≤ (1 − (1 − p)^K)·odd(cap_L4) ≤ odd(cap_L4). This is V2's line 313.

**Load-bearing condition.** Φ must be queried before the attempts and must not be read by admission. referee-v2-a's toy shows the bound failing when a cell is redrawn per attempt and read by admission (`referee-v2-a/toy_first_admitted.log`, 0.4133 against 1/3). Hypotheses (i) and (ii) exclude that case for C1.

## 6. H_F, proof of work and the tensor factor (closes W2)

V2's premise H_F had two parts, a per-message failure bound and a message count. Both are now established from code and the model. Every bound of this section reads only H_FS, which M and M\* share, so it holds in both.

### 6.1 Per-message failure [proved here, from K1 and M]

A field challenge message fails only if more than k of its B candidates are rejected. Under M the candidates are independent and each is rejected with probability ρ ≤ 2^-25. So Pr[fail] ≤ C(B, k + 1)·ρ^{k+1} ≤ (Bρ)^{k+1} ≤ 2^{−(k+1)(R−L)} ≤ 2^-161, because L ≥ log2 B and k satisfies the pool rule. The rule always terminates. The byte cap 2^24 allows at most 2^22 candidates, so R − L ≥ 3. Every honest message has at most 64 elements (K1), so its pool is far within the cap. `final.log` part D checks the exact binomial bound for 13 lengths from 1 to 2^20 and for the largest admissible pool. Given success, the accepted values are exactly uniform (codec comment, `challenge.rs:55-61`).

### 6.2 Message count [read, K2]

Each field message consumes one plan entry, and a plan has fewer than 2^32 − 1 entries. One transcript consumes one plan, so the messages before the root loop, M_0, and the messages of one root phase after the L0 nonce, M_1, satisfy M_0 + M_1 ≤ 2^32 − 1. P_256 restores the plan cursor with Σ_0 (P1), so every phase is bounded separately. Hence Pr[Pre] ≤ M_0·2^-161 < 2^-129, and the F part of δ is at most 2^-129. The δ row of B (10^-12) covers 94/q^4 + M_1·2^-161 for every M_1 ≤ 2^121 (`final.log` part E).

The figure M_0 ≤ 2^20 of V2 and completeness.md was never established. It would give ε_F = 2^-141. This note does not use it.

### 6.3 The tensor factor never fires before the root loop [proved here, from the paper]

A tensor factor θ_g exists only at an evaluation-trace receiver (Figure 4 step 0, "evaluation trace with k > 1 only", line 2786). By (127) those are folds 2 to 5 and T. Every one of them comes after fold 0's attempt nonce. So a zero tensor factor in a run of P_256 always happens inside a root phase, where P_256 restarts. It is charged once per chain inside δ through Theorem 5.1(2), 94/q^4 (cited counts). The pre-root event Pre therefore consists of field pool failures in Y_0 only, and V2's pre-root charge ε_Z = 2^-121.445 is zero. Lemma 4.1 and Corollary 4.3 of V2 hold with this Pre unchanged in form.

### 6.4 Proof-of-work exhaustion [proved here, from K3 and M]

A search at target g tries 2^(g+7) distinct counters. Under M each check is a fresh uniform answer, and it passes with probability 2^-g. So a search fails with probability (1 − 2^-g)^{2^{g+7}} ≤ e^{−128}, by 1 − x ≤ e^{−x} (`final.log` part C, every g in 1 to 57). P_256 makes at most 256·(1 + 6·4,096 + 498) = 6,419,200 searches. So ε_pow ≤ 6,419,200·e^-128 = 2^-162.051. The figure 498 is cited (U7). The per-search bound, formerly cited from `ledger.md` line 159, is now proved.

## 7. Term table for C1 (closes W4)

Each row is the twelve-digit upper bound printed in `completeness-v2/v2.log`. The rows sum exactly to the printed B (`final.log` part E).

| Term | Upper bound | Status |
|---|---:|---|
| ρ_0 | 0.003279282600 | cited |
| ρ_1 | 0.000000001500 | cited |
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

B^256 ≤ 2^-293.694. The smallest N with B^N ≤ 2^-128 is 112 (V2 Section 8).

## 8. Final theorem (Task 4)

**Theorem 8.1 (completeness of F′ at C1) [proved, given M, L, K and C].**

*Model.* M of Section 1.1. H_FS, H_setup, H_o, H_dig and H_off are independent random oracles, and the request is chosen without oracle access.

*Premises.* L1 to L14 (Section 4). K1 to K4 (Section 1.2). The cited results C (Section 1.3), with their sources. These are the paper's results listed there; ρ_0, ρ_1 and the L2 row bound from `carry/argument.md`; g_k, the law on I and (31/128)·Id from `orbit.md`, `l5.md` and `ledger.md`; the encoding charge from `budget.encoding_bound`; the colex law from `range.md`; the witness compositions from soundness.md 1.5, `l5.md` and `D_notes.md`; the Rice cost from `l5.md`; 498 once-only sites from completeness.md 2.6; the tensor counts from `ledger.md` row Z; the offset site lengths of soundness-final.md E1; the digest count N_d ≤ 2^42 of soundness-final.md 5.3; the planner outputs.

*Protocol.* F′ as specified by soundness-final.md Sections 1 and 2. That is E0 (side digest, SHAKE256 streams, byte window and capped Z_q samplers), E1 (keys E_h, F_h and T_{h+1} = F_h), E2 to E4 (prover, rows, realization (b), the norm check with R7), E5 (verifier constants, schedule digest, PROTOCOL_VERSION 9), and R1 to R10. The schedule digest binds the offset profile, the samplers and tags, C1's caps, P_256 with N = 256 and 4,096 attempts, and (λ_FS, Q_max) = (50, 2^64). The profile is a soundness-side declaration. This proof uses it only through the digest, which both sides compute alike. P_256 also satisfies points 3 and 4 of the verdict (P2).

*Policy.* P_256 of Section 2.4 with Definition A, N = 256 root phases and 4,096 nonces at each of L1 to T.

*Configuration.* C1, with caps L4 776,026,197, L5 1,603,011,704 and T 1,135,350,370; 73,231 bytes [measured, planner estimate]; MSIS minimum 169.070 bits, with 173.840 at fold 3 and 195.835 at fold 4 and at T [measured, planner].

*Conclusion.* For every admitted request,

Pr_M[P_256 does not output a proof that the verifier accepts] = Pr_M[P_256 aborts] ≤ B^256 + ε_pow + M_0·2^-161 + ε_samp + ε_coll < 2^-129,

with these values.

| Term | Bound | Source |
|---|---|---|
| B^256 | B ≤ 0.451487605665, so 2^-293.694 | Section 7 |
| ε_pow | 6,419,200·e^-128 = 2^-162.051 | Section 6.4 |
| M_0·2^-161 | M_0 ≤ 2^32 − 1 | Sections 6.1 and 6.2 |
| ε_samp | 91,652,480·(99/2^32)^8 = 2^-176.515 | Lemma 1.1 |
| ε_coll | N_d²/2^257 ≤ 2^-173 at N_d ≤ 2^42 | Lemma 1.1 |

*Proof.*
- The equality is Theorem 3.10, since every output is accepted, for every oracle table.
- Work in M\* first. Lemma 4.1 of V2 gives {abort} ⊆ Pow ∪ Pre ∪ ⋂_n R_n. Pre consists of field pool failures in Y_0 (Section 6.3).
- Lemma 4.2 and Corollary 4.3 of V2 give Pr_{M\*}[abort] ≤ Pr[Pow] + Pr[Pre] + B^256, once Pr[R_n | 𝒢] ≤ B for every n and every 𝒢-history.
- That bound is V2's Lemma 4.4 with the rows of Section 7. V2's Sections 6 and 7 prove the rows in M\*, where every Z_q offset is exactly uniform as the digit laws require, and Lemma 5.3′ replaces V2's Lemma 5.3 where they use it.
- Pr[Pow] ≤ ε_pow (Section 6.4) and Pr[Pre] ≤ M_0·2^-161 (Sections 6.1 and 6.2). Both read only H_FS.
- Lemma 1.1 with X = {abort} adds ε_coll + ε_samp and moves the bound to M.
- The sum is below 2^-129 (`final.log` part G, 80-digit decimal with upward factors). □

*Remarks.*
- With the unestablished count M_0 ≤ 2^20 the bound is below 2^-140.999.
- The conclusion ε < 2^-129 holds for every N_d ≤ 2^47. The cited N_d ≤ 2^42 has five bits of slack.
- Version 2's headline 2^-121.4454 holds with its pre-root tensor charge at M_0 ≤ 2^20, and without that charge for every M_0 ≤ 2^39.5.
- The bound is dominated by ε_F. A schedule-specific count of the field messages in Y_0 would lower it toward 2^-162. The two offset-derivation terms cost less than 2^-172.

## 9. What is and is not established (Task 5)

**Proved here.**
- Theorem 3.10 (acceptance), with Lemmas 3.1 to 3.9. This covers every verifier check of F′ as soundness-final.md specifies it, including R7's norm check, the integer and mod-q carry conditions of Lemma 3.3, and digest agreement at the E1 keys (Lemma 3.2).
- Lemma 1.1, which charges ε_samp for the capped sampler and ε_coll for digest collisions.
- Lemma 5.3′ and its ratio form, which close W3, with freshness taken at the E1 keys.
- The per-message codec bound 2^-161 and the per-search proof-of-work bound e^-128, from the code rules under M.
- The absence of a pre-root tensor-factor event.
- The twelve-digit term table and the final ε (`final.py`, exit 0).
- Theorem 8.1, the assembly.

**Proved in cited archive notes.**
- V2 (completeness-v2.md). Lemmas 4.1 to 4.4 and 5.4, Sections 6 to 8, B ≤ 0.451487605665. Its Lemma 5.3 is superseded by Lemma 5.3′.
- HR (hr.md). π_3 ≤ 0.119194 and the L5 even and odd bounds, under L.
- completeness.md. Lemmas 6.1 to 7.11 as V2 uses them.
- soundness.md 1.3. The lift-route quotients are unchanged.
- soundness-final.md. The specification itself, the row algebra and U3 (P4), and Proposition G3 with Lemma 6.4′ and Proposition 6.5′ (6.2). This note uses its soundness results only to name the norm convention, not as completeness steps.
- Archive B. ρ_0, ρ_1, the L2 row bound, g_k, the law on I, the encoding charge, the colex law (cited, not re-proved).

**Checked in Lean.** The digit laws D1 to D3 and the energy statements behind V2 Lemma 5.1. These are 11 theorems in `offset/lean/OffsetDigits.lean`, which depend only on propext, Classical.choice and Quot.sound under Lean 4.36.0 (`offset/lean/check.log`). I did not rebuild the file. Nothing in Sections 3, 5 or 6 is in Lean.

**Verified by independent referees.**
- referee-v2-a. V2's Theorem 7.9 chain, its constants, the packing port, the exact Lemma 5.3 toy and the C1 planner diff.
- referee-v2-b. Premise L against six real dumps, and an independent simulation with no bound violated.
- referee-soundness. Soundness of F′ at C1 apart from G1 and G2, U3 in the paper's row list, and convention N's identity.
- referee-completeness. Version 1, whose W1 to W6 were applied in V2.
- No referee has read this note or soundness-final.md. Theorem 3.10, Lemma 1.1 and Lemma 5.3′ are unrefereed.

**Assumed.**
- M. H_FS, H_setup, H_o, H_dig (SHA3-256) and H_off (SHAKE256) as independent random oracles, H_FS with full-prefix keys and no sponge-collision term; a request chosen without oracle access (F3). The departure of the concrete offset derivation from ideal offsets is not assumed away. It is charged in ε by Lemma 1.1.
- L1 to L14 and K1 to K4. Read from code, corroborated as listed, not proved. F′ and P_256 are not implemented, so their parts that are not in the unedited code are specification, not code.
- The cited constants and paper results of Section 1.3, used as stated.

**Not established.**
- That the field messages in Y_0 number at most 2^20.
- An independent count of N_d. The bound N_d ≤ 2^42 is cited from soundness-final.md 5.3. This note proves only the preview part (12,583,424 steps) and that any N_d ≤ 2^47 keeps ε < 2^-129.
- Measured bytes for F′. 73,231 is the planner's estimate for the unedited layout, and F′ adds no bytes by count.
- Completeness for adaptively chosen requests (F3).
- An implementation. The side digest, its preview copy and its install at commit (points 3 and 4 of the verdict) are specification. The code at 999b59f0 has no side digest.
- Anything about soundness. G1 and G2 are closed in soundness-final.md, and its profile (50, 2^64) enters this note only through the schedule digest.

## 10. Files

| Path | Content |
|---|---|
| `offset/completeness-final.md` | this note |
| `offset/completeness-final/final.py`, `final.log` | parts A to G: decomposition windows, carry bounds and the byte window sampler; shifted-norm bounds and widths; nonce widths and proof-of-work bound; codec pool bound and plan count; the twelve-digit table; the capped sampler, the Z_q draw count D and ε_coll; ε. Run `python3 -I final.py > final.log`; exit 0, 2 s |
| `offset/completeness-final/accept_toy.py`, `accept_toy.log` | the toy F′ fold of Section 3.10, with the E0 digest and SHAKE256 derivation, the capped sampler, previews with proof of work, conventions N and S, realizations (a) and (b), and the negative controls. Run `python3 -I accept_toy.py > accept_toy.log`; exit 0, about 14 s |
| `offset/soundness-final.md` | the specification (Sections 1 and 2), read and not edited |
| `offset/completeness-v2.md` (V2), `offset/hr.md` (HR) | the appendices |
