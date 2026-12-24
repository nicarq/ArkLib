# Edited Akita at configuration C1: final soundness

**Verdict: PROVED for the direct fp32 schedule relative to the paper's quoted results and the stated model.**

The edit consists of variant Q (inner offsets) and variant F' (response offsets) under repairs R1 to R10. With it, the fp32_dense direct schedule at C1 is knowledge sound, and its knowledge-error bound is the published one term for term. That bound is the paper's (210) plus the terminal-digest term (213), with:

- ε_int(sch) between 2^−114.548 and 2^−114.307;
- the 35 published Module-SIS instances, the weakest at 169.070 bits;
- an offset-digest collision term of 0.

Closing the gaps changed the specification in three places:

1. **Offset derivation.** It is now a side digest of the absorbed messages plus a domain-separated XOF, with a capped, total Z_q sampler.
2. **Norm-check convention.** The binding (92) stays unshifted, and the verifier subtracts õ(r_virt) at the leaf of (90) only.
3. **Fiat-Shamir profile.** The declared profile is (λ_FS, Q_max) = (50, 2^64). Q_max = 2^42 is not admissible under the code-only count of honest queries.

This document replaces [soundness.md](soundness.md) and [soundness-fprime.md](soundness-fprime.md) for the direct schedule. It answers the gaps G1 to G3 and the wrong statements W1 to W3 of [referee-soundness.md](referee-soundness.md).

## 0. Scope, model, labels

**Schedule.**
- fp32_dense, direct, final 30:1.
- q = 2^32 − 99 = 4,294,967,197 and E = F_{q^4}, so log2|E| = 127.99999987.
- Levels: L0 and L1 use coefficient packing with QuotientLift, d_A = 2048. L2 to L5 use evaluation trace with ReducedEvaluation, d = 128. T is the terminal.
- Proof size: 73,231 bytes (planner estimate, from revision 999b59f0 plus the archived probe patch; see Sources).

**C1** keeps the published caps and multiplies only the L5 cap by 1.1:

| Level | C1 cap S_max |
|---|---:|
| L4 | 776,026,197 |
| L5 | 1,603,011,704 |
| T | 1,135,350,370 |

The schedule has:
- no setup-offloaded edge: `root_accumulated_setup_prefix_len: 0`, no precommitted groups, `recursive_stage3=[0,0,0,0,0]`;
- no chunking: `num_chunks: 1` at every fold in `pricing/security_published.txt`;
- one polynomial and one opening claim (`num_polynomials: 1`, so Λ = 1).

**Sources.**
- The paper is `refs/akita.txt`; line numbers refer to it.
- Code references are to the sources of revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719, as in the pristine checkout `~/.cargo/git/checkouts/akita-deccb47facf8d8da/999b59f`, whose tracked sources are those of HEAD in `/tmp/akita-w2/akita`. They were read, not executed.
- The planner figures (proof size, caps, MSIS bits, the C1 plan) come from `/tmp/akita-w2/akita` at that revision plus the archived patch `pricing/planner-probe.patch` (7 files, +217 −16), not from the bare revision. The patch adds a probe and flag-gated planner variants, and its one live change, a cap multiplier, is neutral at factor 1.0. At factor 1.0 the patched planner reproduces the schedule rows of the committed artifact exactly (completeness-final.md Section 1.3; `fixes-final/code_facts.log` part 6).
- F′ and P_256 are not implemented. Every code reference supports the unedited protocol that F′ inherits.

**Numbering.**
- The brief's "Theorems 10.16/10.17" are Definitions 10.15 and 10.16 and Theorem 10.17 in `refs/akita.txt`.
- The brief's "Lemma 10.45, terminal digest" is Lemma 10.47 there, with equations (212) and (213). Theorem 10.45 is the composition with an application segment.

**Model.**
- **A1 (the paper's).** H_FS is a classical random oracle on message keys, and the duplex-sponge transcript is modelled as in Section 10.1. H_setup is the domain-separated setup oracle (lines 1957 to 1959), and the terminal digest oracles H_o are those of Lemma 10.47.
- **A2.** H_dig (SHA3-256 under the tag T_DIG) and H_off (SHAKE256 under the tag T_OFF) are drawn independently of H_FS.
  - The soundness proof uses only this independence. It holds for every fixed pair (H_dig, H_off).
  - Statements on the completeness side additionally model the two as independent random oracles.
- **Assumption, not proved (G4).** H_FS (spongefish's Keccak duplex sponge), H_dig (SHA3-256) and H_off (SHAKE256) are three Keccak-based functions. A2 takes them to be independent on the strength of domain separation alone: distinct tags, checked against the domain strings extracted from the sources (part 1), and distinct SHA-3 padding. No indifferentiability or joint domain-separation statement is proved for the three. No term for sponge-state collisions of H_FS is carried, as in the paper. Soundness uses only the independence: (F) holds for every fixed pair (H_dig, H_off). The random-oracle modelling of H_dig and H_off, and the restriction to requests chosen without oracle access, belong to the completeness statement.
- **A3.** Ordinary Module-SIS is hard at the planner's estimates for every instance in I(sch).
- **A4.** These inputs are used only for the admissibility condition S2, not by the soundness proof (Definition 9.2, lines 4021 to 4022). They are the honest-count inputs cited from completeness.md 2.6: 498 once-only proof-of-work sites, k_g = 1, and E_plan ≤ 2^16 (the code guarantees only E_plan < 2^32).

**Labels.**
- **[proved here]**: the proof is in this document, and the scripts check it where they can.
- **[quoted: result; hypotheses checked]**: a paper result used as stated, after checking the hypotheses that the edit touches.
- **[computed]**: produced by `soundness-final/final_checks.py` (69 checks, exit 0) or by a script named on the spot.
- **[assumed: A_i]**: part of the model.
- **[read]**: a statement read from the paper's text or from the code, used for context (Section 7.5) and not as a proof step.

No step inside the scope carries another label.

## 1. Specification of the edited protocol

### E0. Offset oracle

**Side digest (H_dig).**
- The transcript object keeps a 32-byte value d next to its sponge. On creation it sets d := SHA3-256(T_DIG).
- Every absorb of a byte string m into the transcript sets d := SHA3-256(T_DIG ‖ d ‖ LE64(|m|) ‖ m).
  - m is the word-aligned bytes exactly as absorbed.
  - This covers the protocol and session tags, the schedule digest, the statement, every proof message, every fold attempt nonce and every accepted proof-of-work nonce.
- Nothing else changes d: not a squeeze, not a challenge value, not an unaccepted proof-of-work candidate, not the 8 proof-of-work check bytes.
- Cloning the transcript clones d. `FoldPreview::new` copies the live sponge into a fresh detached channel for each attempt (`proof_stream.rs:960-975`, copy at 967), and under F′ it copies d with it, so each attempt has its own d.
- Prover and verifier each maintain d. It is never sent.
- T_DIG := protocol_tag("akita-pcs/offset-digest/v9"). `protocol_tag` zero-pads a name to 32 bytes (`jolt-transcript/src/codec.rs:35`).

**Derivation (H_off).**
- Each site s has:
  - a digest value d_s, which is d at the site's key (E1);
  - a 16-byte tag ℓ_s = LE32(level) ‖ LE32(object) ‖ LE32(group) ‖ 0^4, where the objects are resp 1, t 2, F1 3, F2 4, e 5, H1 6 and H2 7.
- Coordinate i of the site, in the canonical order of R3, reads chunk j = ⌊i/4096⌋ of the stream X_{s,j} := SHAKE256(T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j)).
- T_OFF := protocol_tag("akita-pcs/offset-xof/v9").
- Neither tag is prefix-comparable with any of the 17 domain names that part 1 extracts from the Akita, jolt-transcript and spongefish sources, or with the v9 renamings of the akita-pcs tags (R10), written or zero-padded [computed, part 1]. T_DIG, T_OFF and the v9 tags belong to the unimplemented edit, and none of them occurs in the code.

**Response sampler.** Coordinate i takes byte (i mod 4096) of its chunk and maps it as follows. All three windows are exactly uniform [computed, part 1].

| Level | Window | Offset from byte b |
|---|---|---|
| L2 | W_2 = [−136, 119] | b − 136 |
| L3 | W_3 = [−16, 15] | (b mod 32) − 16 |
| L4, L5 | W_4 = W_5 = [−32, 31] | (b mod 64) − 32 |

**Z_q sampler.**
- Within one chunk, elements consume the 32-bit little-endian words of X_{s,j} in order.
- An element takes the first word w < q. If 8 consecutive words are all ≥ q, it takes the eighth word mod q.
- The sampler is total, reads at most 8 words per element, and is within (99/2^32)^8 = 2^−202.97 of uniform per element [computed, part 1].
- This replaces the unbounded rejection of soundness.md 1.1. Section 5.4 explains why totality matters.

We write Off_s(π) for the offsets of site s on a transcript prefix π. By construction, Off_s(π) is a function of the absorbed messages of π and of (H_dig, H_off), and of nothing else.

### E1. Keys and derivation sites

The order within level h follows Figure 4 of the paper and the code (`fold/challenges.rs:24-38`, `fold/mod.rs:110-119, 275-282`, `transcript_grinding/replay.rs:570-600`):

… ṽ (L2 to L5) → **[E_h]** → v_pub^(h) → ϑ → attempt nonce → proof-of-work nonce → **[F_h]** → c_h (squeezed with nothing absorbed in between) → C_{W,h+1} → α_h, τ0, τ1 → range, norm and fused sum-checks → …

**Keys.**
- **E_h** is d after the last absorb before v_pub^(h):
  - at L0, the preamble and application messages;
  - at L1, L0's handoff v_W;
  - at L2 to L5, ṽ.
- **F_h** is d after fold h's accepted proof-of-work nonce. It digests exactly the messages of the stage input of c_h.
- **T_{h+1} := F_h.** The inner offsets of the successor commitment C_{W,h+1} are keyed at F_h.

| Level h | T_h objects (key F_{h−1}) | E_h objects (key E_h) | o^(h) (key F_h) | Rows edited |
|---|---|---|---|---|
| L0 | none (root, R1) | u_e 262,144; u_H1 256; u_H2 128 | none | (102'), (100'), (106'), (47') for H |
| L1 | u_t 225,280; u_F1 1,024; u_F2 128 | u_e 56,320; u_H1 256; u_H2 128 | none | (102'), (100'), (104'), (105'), (106'), (47') for F and H |
| L2 | u_t 38,400; u_F1 256; u_F2 128 | u_e 3,840; u_H1 256; u_H2 128 | 131,072 in W_2 | (103''), (101'), (104''), (105'), (106'), (47') |
| L3 | u_t 12,288; u_F1 256; u_F2 128 | u_e 1,536; u_H1 256; u_H2 128 | 65,536 in W_3 | as L2 |
| L4 | u_t 7,168 | u_e 1,024 | 32,768 in W_4 | (103''), (101'), (104''), norm (81') to (93') |
| L5 | u_t 7,168 | u_e 896 | 16,384 in W_5 | as L4 |
| T | none | none | none | none. The terminal tests L5's primed rows |

That is 619,520 inner offsets and 245,760 response offsets per verification. The inner lengths come from `soundness/cost.log`. Every rebuilt successor-witness length equals the published one.

### E2. Prover changes

At each site, the prover decomposes the shifted value:
- t̂ = G^{-1}_{b_open}(A s + u_t);
- û_1 = G^{-1}_{−2}(B x + u_F1) for each slice x of t̂;
- ξ_2 = G^{-1}_{−2}(F_1 û_1 + u_F2), with p = F_2 ξ_2;
- ê = G^{-1}_{b_open}(e + u_e);
- v̂_1 = G^{-1}_{−2}(D ê + u_H1);
- ξ_2 = G^{-1}_{−2}(H_1 v̂_1 + u_H2).

At L2 to L5, the prover commits the digits ŷ of y := z + o^(h) in place of the digits of z. It admits the attempt on y and decomposes y with no dropped carry (R8).

### E3. Rows (Figure 5, lines 3300 to 3352)

The response read by every row is z := G_{b_z} ŷ − o^(h) at L2 to L5, and z := G ẑ at L0 and L1.

```
(104')   Σ_i c^A_i (G t̂_i − u^t_i) = A z                          L1; L0 keeps (104)
(104'')  Σ_i c^A_i (G t̂_i − u^t_i) = A (G_{b_z} ŷ − o^(h))          L2 to L5
(105')   B x_σ − G_{−2} û_{1,σ} = −u_{F1,σ}                         compressed C_{W,h}: L1 to L3
(106')   D ê − G_{−2} v̂_1 = −u_H1                                  compressed D: L0 to L3
(47')    K_1 ξ_1 − G_{−2} ξ_2 = −u^(2),  (K_1, u^(2)) ∈ {(F_1, u_F2), (H_1, u_H2)};  (48) K_2 ξ_2 = p unchanged
(102')   Σ_i c_i (Ĝ ê_i − Pack(u^e_i)) = L(G ẑ)                    L0, L1
(103'')  Σ_i c_i (G ê_i − u^e_i) = aᵀ (G_{b_z} ŷ − o^(h))           L2 to L5
(100')   target v_root + Σ_{g,c,i,t,u} ω^(100)_{g,c,i,t,u} u^e_{g,c,i,t,u}   L0, L1
(101')   target v̄_root + Σ_{g,c} ϑ_{g,c} θ_g ω_{Tr,g}(u^e_{g,c})            L2 to L5
```

**At α, lift route (L0, L1).** In (113) to (115), replace:
- [t_i](α) by [G t̂_i](α) − u^t_i(α);
- [e_i](α) by [G ê_i](α) − u^e_i(α);
- each compression image likewise.

**At α, quotient-free route (L2 to L5).**
- The residual Y_r(α) of (120) gains Σ_i Σ_j u_{i,j} κ_{c_i,α}(j) for the inner offsets, with κ from (117).
- (105'), (106') and (47') use κ_{1,α}(j) = α^j.
- The response offsets enter through realization (b) below and do not enter Y_r(α).

### E4. Fused sum-check and the norm check (L2 to L5, norm at L4 and L5)

**Realization (b) in (125).** Let ū be the vector on the witness cube with ū(π(u, 0)) = o_u at the plane-0 response cells and 0 elsewhere. Only the relation term is shifted:

```
(125')   V_{α,τ1} + γ s_claim = Σ_x [ (w̃(x) − ũ(x)) m_τ1(x) + (γ eq̃(r_virt, x) + ζ_bin eq̃_Ibin(r_virt, x)) w̃(x)(w̃(x) + 1) ]
```

**Norm check at L4 and L5.** It is written out in full in Section 6.1. The verifier:
- computes õ(r_virt) and ũ(r_2), N_A E×K multiply-accumulates each;
- subtracts õ(r_virt) at the leaf of (90');
- leaves the binding (92) and its summand P_bind in (93) unshifted.

### E5. Verifier constants, digest and version

- **R7 bound.** The per-claim bound |p̄| ≤ block_len·(b/2)² (`stages/physical_l2_norm.rs:182-197`) becomes block_len·B'_a·B'_{a'}, with B'_0 = 63 and B'_1 = 32. block_len stays min(no-wrap limit, 4096, N_A) = 4096.
- **Schedule digest (R4, R10).** It binds the offset profile, the samplers and tags, the C1 caps, the retry policy P_256 with N = 256 root phases and 4,096 attempts per fold, and (λ_FS, Q_max) = (50, 2^64).
- **Version.** PROTOCOL_VERSION becomes 9 and the tags become v9. A v8 verifier then never accepts an edited proof, and the reverse holds too.

## 2. Normative requirements R1 to R10

- **R1.** There MUST be no offsets on:
  - the root application commitment;
  - registered setup commitments' t̂ and F digits;
  - the terminal.
- **R2.** H_dig and H_off MUST be separate from H_FS. They are domain-separated by T_DIG and T_OFF, never absorbed into the transcript, and never programmed. The verifier MUST recompute every offset. The proof carries none, and a verifier MUST NOT read an offset or a digest from the proof.
- **R3.** Offsets MUST use canonical indexing that does not depend on chunking or batching:
  - u_e by (g, c, i, t, u) of (100);
  - u_t by the A-image order;
  - u_F and u_H by slice and row;
  - o^(h) by response coefficient.

  Each successor commitment MUST be keyed once, at its creation site T_{h+1} = F_h.
- **R4.** The schedule digest MUST bind the offset profile: sites, lengths, tags and samplers.
- **R5.** There MUST be one vector o^(h) per fold attempt. The A row, the fold row, the norm limbs and the leaf of (90') MUST all read it.
- **R6.** Offsets MUST be derived as in E0 and E1:
  - from the side digest of absorbed messages only;
  - at E_h for u_e and u_H;
  - at F_h for o^(h) and T_{h+1};
  - with the capped Z_q sampler and the byte window sampler.

  No key may include a message absorbed after its site, and no offset may come from the sponge state.
- **R7.** In the norm check:
  - the binding (92) and P_bind MUST be unshifted;
  - the prover MUST send the unshifted z̃_a(r_virt);
  - the verifier MUST use z̃_0(r_virt) − õ(r_virt) at the leaf of (90') for plane 0 only;
  - B'_0 = 63, (87') MUST hold, and the per-claim bound is block_len·B'_a·B'_{a'};
  - the direct route is allowed only if max{U_dir', S_max} < q.

  Realization (b) MUST shift only the m_τ term of (125).
- **R8.** The prover MUST admit on y, decompose y, and reject a dropped final carry. This is a completeness requirement.
- **R9.** The response-offset target MUST be realized by the shifted witness (125'). This needs U3, proved in step P4.
- **R10.** The schedule digest MUST bind:
  - the response-offset profile (levels 2 to 5, windows, samplers);
  - the C1 caps;
  - the retry policy P_256 with N = 256 and 4,096 attempts;
  - (λ_FS, Q_max) = (50, 2^64);
  - PROTOCOL_VERSION 9.

## 3. Theorem and bound

**Theorem F (knowledge soundness of the edited fp32 direct schedule at C1).**

Setting:
- sch is the published fp32_dense direct schedule.
- sch' is sch with E0 to E5 under R1 to R10, at C1. sch' is a specification and is not implemented.
- The model is A1 to A3. A2's independence of H_FS from H_dig and H_off, three Keccak-based functions, is assumed on the strength of domain separation and is not proved (Section 0, G4).
- P* is a classical random-oracle prover that makes at most Q queries to H_FS, the verifier's included. Its queries to H_setup, H_dig and H_off are unbounded and not counted. Its Q_dig queries to the terminal digest oracle enter only ε_dig.

Then there are:
- an extractor E that runs P* at most (Q + 2)·Tree_ck(sch) times in expectation;
- for each I ∈ I(sch), an ordinary Module-SIS algorithm B_I with the running time of (200) plus O(865,280) offset evaluations per run,

such that in the knowledge experiment of Definition 3.7, with the batch statement of Theorem 10.46:

```
κ(P*, E) ≤ (Q + 1) ε_int(sch) + Δ_setup + Σ_{I ∈ I(sch)} Adv_I(B_I) + ε_dig(Q, Q_dig)        (F)
```

The first term may be replaced by the address sum (211). For Q ≤ Q_max = 2^64, the first term is at most 2^−50.31, which gives the declared λ_FS = 50.

| Term | Published fp32: (210), line 6294, with Lemma 10.47 | Edited sch' at C1 |
|---|---|---|
| (Q + 1) ε_int | ε_int(sch) from (194) | the same ε_int(sch) as an expression and in value (P17). ε_int ∈ [2^−114.548, 2^−114.307] |
| Δ_setup | at most N_setup·q·2^−w, (36) | the same |
| Σ Adv_I | 35 instances, minimum 169.070 bits | the same 35 instances, keys and bits. The L5 radius at C1 is 2^43.979, inside its key 2^44 (P18) |
| ε_dig | (213), terminal t and e digests | (213), unchanged (P15) |
| offset-digest collisions | none | 0 (Section 5.3) |
| Q | H_FS queries, Q ≤ Q_H + Q_ver | the same. H_dig and H_off are auxiliary |

The two bounds are the same expression with the same values. At a fixed Q_max the edit costs 0 bits.

## 4. Proof

The proof applies Theorem 10.46 to sch'. Its hypotheses are:
- the checkpoint structure of Proposition 10.44 and Theorem 10.17 for the auxiliary environment aux' = (z, O'), where O' = (H_o, H_dig, H_off);
- extraction-admissibility, items (i) to (iii) of Definition 9.2;
- S1 and S3 for the declared profile.

S2 is not used by the proof. Definition 9.2 says "the extractors of Section 10 use items (i)–(iii)" (lines 4021 to 4022). Theorem 10.46 reads item (iv) only in its budget step (line 6330), which uses S3, and in its closing sentence, which uses S1.

**P1. [proved here] Lemma G1.1: offsets are a total deterministic function of the absorbed messages.**

For every pair (H_dig, H_off), every site s and every prefix π, Off_s(π) is defined. It is computed in O(n_s) hash-block evaluations, n_s being the site length, and depends on π only through its absorbed messages.
- d is a left fold of SHA3-256 over the absorbed messages, in order, with injective length framing, and starts at the start of the transcript.
- Squeezes do not enter it.
- The window sampler reads one byte per coordinate.
- The Z_q sampler reads at most 8 words per element and always returns an element of Z_q.

The checks are in `final_checks.log` part 1: exact windows, the all-rejecting input, prefix-consistent canonical indexing, and length framing.

**P2. [assumed: A2; proved here] Lemma G1.2: aux' is independent of the challenge table J.**

Under A2, H_dig and H_off are drawn independently of H_FS. The setup z and H_o are independent of J by A1.

This is the convention the paper uses for H_setup ("domain separation makes independent", lines 1957 to 1959) and for H_o (Lemma 10.47). The domains really are separate:
- T_DIG and T_OFF differ from each other and from every domain string extracted from the sources, and from the edit's v9 tags [computed, part 1];
- SHA3-256 and SHAKE256 differ in their domain padding;
- neither is the transcript's duplex sponge.

No soundness step uses any distribution of H_dig or H_off (P13). The separation above is by tag and padding. No indifferentiability statement for the three Keccak-based functions is proved (Section 0, G4).

**P3. [proved here] Lemma G1.3: keying.**

- **(a)** Every offset that a row of level h reads is keyed at E_h, at F_{h−1} = T_h, or at F_h. Each is a prefix of the stage input of the fold challenge c_h.
  - E_h precedes v_pub^(h), which precedes the nonces.
  - F_h ends with the proof-of-work nonce, after which c_h is squeezed with nothing absorbed in between. Remark 10.18 puts the work bits and the challenge on one answer.
- **(b)** The offsets of a successor commitment C_{W,h+1} are keyed at F_h, which ends before C_{W,h+1} is absorbed. Every stage input that contains C_{W,h+1} therefore contains F_h.
- **(c)** The maps of the checkpoint structure read offsets only at keys inside their input:

| Map (Definition 10.16) | Its input | Offsets read | Keys | Inside the input |
|---|---|---|---|---|
| Comb at c_h (Corollary 10.32') | certificates sharing the stage input of c_h | T_h, E_h, o^(h) in the children's branch relations | F_{h−1}, E_h, F_h | yes, by (a) |
| Cand_ℓ, Good_ℓ at α_h | certificate through C_{W,h+1} and its successor source | level-h branch relation (T_h, E_h, o^(h)). The source decommits C_{W,h+1} under T_{h+1} | ≤ F_h | yes, by (a) and (b) |
| Coll_ℓ at α_h (Corollary 10.25') | two certificates with the same input at α_h | T_{h+1} | F_h | yes, by (b) |
| D, Bad_t on the segment from α_h to c_{h+1} (Lemma 10.42') | stage inputs of the segment | the tables of the pending claims at level h (T_h, E_h, o^(h)). At the end, the scalar row with partials computed from σ, which reads no E_{h+1} offset (Lemma 10.42(ii)) | ≤ F_h | yes |
| Comb at the terminal, Wit at the root | terminal and root prefixes | none (R1) | none | not applicable |

Every offset is keyed before the challenge of the stage that uses it. Siblings, which share the stage input of c_h, compute the same Off values. The order is the paper's Figure 4. The code matches it (soundness-fprime.md 1.4; referee item 1) [quoted: Figure 4; code read].

**P4. [proved here] Row algebra, and U3.**

*Honest prover.*
- G t̂_i − u^t_i ≡ t_i coefficient-wise, so [G t̂_i](X) − u^t_i(X) = t_i(X) as polynomials of degree below d. The same holds for e, F and H.
- The lifted products, and hence the honest quotients at L0 and L1, are the published ones.
- G_{b_z} ŷ − o = z exactly over Z.

*Any prover.*
- On the lift route, the lifted residual of a primed row is the published residual minus Σ_i c_i(X) u_i(X). That sum has degree at most 2d − 2 (W2), so the residual has degree below 2d_max. Lemma 7.1 [quoted; hypotheses unchanged] gives k_ring = 2d_max.
- On the quotient-free route, the offset terms are reduced constants fixed before α (P3). Theorem 7.4 [quoted; hypothesis "witness and every additive target fixed before α", line 3551] gives k_ring = d.

*U3.* In Figure 5, the response z_g appears only in family 1, (102)/(103), and family 2, (104) (lines 3311 to 3334). Families 3 to 6 read x_B (t̂ slices), ê, the compression digits and the scalar row (lines 3336 to 3352). So M(α)(w − ū) = y(α) on the cube is exactly (103'') and (104''). The range and binary terms read the committed digits, which is intended, because they certify the digits of y.

*Degree.* (w̃ − ũ)·m_τ1 is multilinear times multilinear, so the summand degree 3 of (125) is unchanged.

The toy checks are `soundness/algebra_check.py` (17 checks) and `soundness-fprime/rows_check.py` (23 checks), both rerun with exit 0. rows_check's log is byte-identical to the stored one. algebra_check has no stored log.

**P5. [proved here] Lemma 4.3': the compression chain under equal offsets.**

Take two openings ξ, ξ' of the same p under the same (u^(1), u^(2)).
1. By (48), K_2 ξ_2 = K_2 ξ'_2. Either ξ_2 ≠ ξ'_2, which is a K_2 collision of the published norm, or ξ_2 = ξ'_2.
2. In the second case, (47') gives K_1 ξ_1 = G_{−2} ξ_2 − u^(2) = K_1 ξ'_1. Either that is a K_1 collision, or ξ_1 = ξ'_1.
3. In that case x = G_{−2} ξ_1 − u^(1) = x'.

The differences are digit differences in the published alphabets, so the instances are the published ones. Under unequal offsets, the chain ends at the inhomogeneous target u' − u. That is why P8 needs equal offsets [computed, part 5].

**P6. [proved here relative to Lemma 10.23, quoted] Definitions 10.21' and 10.22', Lemma 10.23'.**

Replace t by t* := G t̂ − u_t and e by e* := G ê − u_e in Definitions 10.21 and 10.22. The proof of Lemma 10.23 (lines 5174 to 5210) builds z_A = ι(c̄')ι(c̄)s − ι(c̄)ι(c̄')s' and uses only that both weak openings decommit the same image. With a common t*, that holds, and the norm bounds (176) and (177) are unchanged.

The node profile becomes φ^off = (shape, public data, offsets), and Corollary 10.25' holds whenever φ^off agrees. The referee's planted-kernel check (`referee_checks.log` part 3) exercises the collision branch across attempts with different response offsets.

**P7. [proved here relative to Theorem 10.31 and Corollary 10.32, quoted] Sibling extraction.**

Definition 10.30(i) fixes one prefix that ends immediately before the fold challenge. So all children of a fold-h node share F_h, and by P1 and P3 they share o^(h), T_h, E_h and T_{h+1}.

The subtraction (lines 5476 to 5514) gives:
- c̄(G t̂_q − u^t_q) = A(G ŷ^1 − o) − A(G ŷ^0 − o) = A G(ŷ^1 − ŷ^0);
- the matching fold-evaluation identity.

So s := c̄^{−1} G(ŷ^1 − ŷ^0) satisfies A s = t*_q and aᵀ s = e*_q. The response difference has no offset. Hence:
- β̄_∞ = Δ_f^cert;
- ‖ι(c̄)s‖_2 ≤ 2√S_max;
- the ℓ∞ radii 4ωΔ_f are unchanged: 53,477,172; 507,780; 507,780; 126,852 (`soundness-fprime/sis_fprime.log`, match True).

The toy checks are `siblings` and `extraction` in rows_check.

**P8. [proved here] Corollary 10.25': every comparison uses equal offsets.**

The extractor of Theorem 10.17 combines transcripts only through Comb_r, whose inputs share a stage input (Definition 10.16(iv)), and Coll_ℓ, whose inputs have equal ξ_ℓ (item (vi)). The extractor enforces both (lines 8862 to 8888).

Inside these maps, sources are compared in three ways:
- for one commitment of the shared input: an incoming C_{W,h} at Comb, through Lemma 10.23 and the tensor-prefix leaves of Lemma 10.28; or C_{W,h+1} at Coll;
- for root commitments across occurrences (Theorem 10.45);
- against the setup reference (Lemma 10.39).

In the first case, the commitment's offsets are keyed before its absorb (P3(b)), so the shared input contains their key and both sides read the same Off value. Root commitments carry no offsets (R1), and the direct schedule has no setup reference.

The referee independently rebuilt the list of comparison sites from the paper: lines 5359, 5369, 5431, 5458, 5472, 5513, 5903, 5919, 5946, 6134, 6166, 6173, 6250, 3900 and 8732, plus the chunked sites 6905 and 6936, which are absent here. Each of them falls under one of these cases (referee item 2).

**P9. [proved here] The shifted norm check certifies ‖G ŷ − o‖² exactly.**

See Proposition G3 in Section 6.2. This also gives compatibility condition C1 of Definition 9.2 (line 3965): "a Euclidean certificate bounds the complete reconstructed response used by that equation."

**P10. [proved here relative to Lemma 10.42, quoted] Lemma 10.42': segment soundness with the published bad sets.**

D and Bad_t are built as in the proof (lines 6010 to 6075). Every table in a pending claim is computed from σ, the prefix and aux' (Remark 10.43), because the offsets read are Off values at keys inside the input (P3(c)). Each kind of stage is handled as follows:
- **Ring reduction.** P4: k_ring − 1 exceptional values.
- **Multilinear batches and scalar batches.** The row count, the claim count and the degrees are unchanged.
- **Sum-check rounds.** The final checks of (90') and (125') are evaluations of public multilinear functions (õ, ũ) and of the prover's evaluations.
  - If v_0 ≠ z̃_0(r_virt), the false evaluation becomes the pending claim tested by (92) and (93), exactly as published.
  - If v_0 is true, the leaf is the true P'_norm(r_virt), by multilinearity.
- **Binariness.** The set I_bin and the residual are unchanged.
- **Integer norms.** By Proposition G3, if every claim p' is true, the reconstruction equals E'_int(ŷ) = Σ_u (G ŷ − o)_u², so a false norm obligation forces a false claim. The bad set is empty, as published.
- **Level boundary.** Unchanged. The pending claim at the input of c_{h+1} is the scalar row with partials computed from σ.

Every bad set has its published size, so the numbers N^st_t are the published ones.

**P11. [quoted: Proposition 10.29; hypotheses checked] Terminal.**

T carries no offsets (R1). The subtraction s*_i = (Δc_i)^{−1}(z^(i,1) − z^(i,0)) with A_term s*_i = t_i uses only clear values. The collision bound (182) uses the published T cap. L5's primed rows on w^(6) are tested at L5's α by P10. soundness-fprime.md 5.1 checked the proof step by step.

**P12. [proved here relative to Proposition 10.44, quoted] Checkpoint structure of sch'.**

The data of Definition 10.16 are the published data with these substitutions:
- **Certificates.** Unchanged in form. They contain the keys of P3.
- **Comb.** Corollary 10.32' (P7), or the terminal subtraction (P11).
- **Cand_ℓ, Good_ℓ.** The successor source and its exact branch relation with the primed rows.
- **Coll_ℓ.** Corollary 10.25' (P8).
- **D, Bad.** Lemma 10.42' (P10).
- **Wit.** Src(ω).

Item by item:
- (iv) holds by P7.
- (v) and (vi) hold by P8, because "two certificates with the same input at α contain the same successor payload" (line 6172), read with the same T_{h+1} offsets.
- (vii) holds by P10.
- (viii) holds because root offsets are absent.

Every map is deterministic, polynomial time and total for every aux' (P1). The stage errors and the tree size Tree0_ck(sch) are the published ones.

**P13. [quoted: Theorem 10.17; hypotheses checked] Checkpoint extraction holds with Good = every aux'.**

This is Proposition G1.4 in Section 5.2. It gives (160) with Pr[aux' ∉ Good] = 0.

**P14. [quoted: Theorems 10.45 and 10.46; hypotheses checked] Root and Fiat-Shamir.**

Λ = 1, so Theorem 10.46 takes its one-claim branch: Proposition 10.44 plus the setup, extraction and Module-SIS steps of Theorem 10.45, which involve no offset (R1). Extraction-admissibility of sch':

| Condition (lines 3959 to 4004) | sch' |
|---|---|
| I1 to I3 | unchanged. The root has no offsets, the source shapes are unchanged, and the final edge is TerminalInnerState |
| C1 local relations, Euclidean certificate | P9 |
| C2 dimensions, alphabets, challenges; C3 shapes | unchanged (rebuilt witness lengths are equal) |
| C4 certified digits | offset digits use the published alphabets. The response digits are those of y in A_{b⋆} |
| C5, C6 | vacuous: no offloaded edge, no setup group |
| E1 challenge families, E2 fold-challenge samplers, E3 tree size | unchanged. Offsets are not challenges |

S1 holds by P18, and S3 by P19.

**P15. [quoted: Lemma 10.47; hypotheses checked] Terminal digests.**

The t and e last-block digests and their positions are unchanged: the t digest precedes the predecessor's ring-reduction and sum-check challenges, and the e digest precedes the terminal nonce. The tags of H_o (FIELD_DIGEST_TAG) and of H_dig differ, so ε_dig of (213) is added unchanged and is not multiplied by Q + 1.

**P16. [proved here] Lemma 10.20 with aux'.**

Lemma 10.20 (line 5015) lets B sample (z, O) independently of the embedded matrix. B_I samples H_dig and H_off lazily, which simulates them perfectly, at a cost of 865,280 offset evaluations per run. If A2 is read as "fixed concrete functions", B_I simply evaluates them.

**P17. [proved here; computed] ε_int(sch') = ε_int(sch).**

Every term of (188) to (194) is unchanged:
- |C^acc| (offsets are not challenges);
- k_ring (P4);
- ⌈log n_h⌉ (same rows);
- µ'_h (same witness lengths);
- β_h (same I_bin);
- the range-tree shapes (same alphabets);
- N^norm_h = N_pair + δ_f (block_len stays 4096; Section 6.3);
- the degree-3 relation (P4);
- ε_tensor, ε_grp, ε_term and ε_batch (same receivers and claims);
- o_h = 0 (no offloading).

The computed bracket from (189) is ε_int ∈ [2^−114.548, 2^−114.307] [computed, part 4].

| Input | How it was obtained |
|---|---|
| \|C\| | exact sizes: 2^128.088 at L0, 2^129.621 at L1 to L3; the certified 2^128 (retained 2^128.563) at L4, L5 and T |
| W_h, k_ring, µ' | blocks, (186) and witness lengths |
| N^norm | from the code's block_len |
| ⌈log n_h⌉ ≤ 32, β ≤ 1, a b⋆ = 128 tree shape, ε_tensor numerator ≤ 111, ε_grp numerator ≤ 15 per receiver | generous caps at the upper end |

The two ends of the bracket differ by 0.24 bits, and the bracket is common to both protocols.

**P18. [computed; planner bits quoted] I(sch') = I(sch) at C1.**

See Section 9. The ℓ∞ instances read only Δ_f (P7). The three ℓ2 instances read S_max, and their C1 radii are 2^42.932, 2^43.979 and 2^43.481, inside the keys 2^43, 2^44 and 2^44.

**P19. [computed] S2 and S3 for the declared profile.**

See Section 7.
- S3: (2^64 + 1)·ε_int ≤ 2^−50.31.
- S2: the honest worst case under P_256 is 2^41.614 with E_plan ≤ 2^16 (A4) and 2^42.022 with the code-only bound E_plan < 2^32. Both are below 2^64, with 21.98 bits of margin over the code-only count.

The per-search bound of 2^19 hashes is derived from code constants. The least b with |C|·2^b ≥ 4095·2^128 is 12, and the nonce range is 2^(b+7) (`akita-transcript/src/grinding.rs:1-12`) [computed, part 4].

**Assembly.** Theorem 10.46 with P12 to P14 and P16 to P18 gives (210) for sch' with the published ε_int, Δ_setup and I(sch). Lemma 10.47 with P15 adds ε_dig. No step adds a term for H_dig or H_off (Section 5.3). This proves (F). □

## 5. G1: the offset oracle

### 5.1 The realization chosen, and the ones rejected

**Chosen.** H_off is a separate oracle in aux, keyed by a side digest of the absorbed messages (E0).

**Rejected: clone-squeeze (`sponge_fingerprint`, `proof_stream.rs:912`).**
- It makes offsets answers of H_FS at a new address of the fold key.
- A checkpoint retry would then redraw them: step 3 of the extractor "replaces every entry whose key extends i" (line 8875).
- Definition 10.16(i) would need a coordinate that is never branched and has weight zero.
- That extension is not proved, so the realization is excluded (R6).

**Rejected: zero-weight coordinates of an indexed stage.** This needs the same extension of Definition 10.16(i) and of Lemma 10.2. It is not proved, so it is not used.

### 5.2 Proposition G1.4 [proved here]: Theorem 10.17 for stages that read offsets from aux'

**Statement.** Let aux' = (z, O') with O' = (H_o, H_dig, H_off). For every value of aux', items (iv) to (viii) of Definition 10.16 hold for the structure of P12. Every map of that structure is deterministic, polynomial time and total. Hence Theorem 10.17 applies with Good equal to the set of all environments, and (160) holds with Pr[aux' ∉ Good] = 0.

**Proof.**
1. **Allowed reads.**
   - The aux clause (lines 4759 to 4767) lets "the prover, the verifier, the relations, and the maps of Definition 10.16 … read z and query O".
   - The offsets are O' evaluated at inputs computed from the certificate's own messages (P1). Each map is a published map composed with Off, so it is deterministic and polynomial time.
   - It is total for every aux' because the sampler is capped. That totality is what the proof needs: "its maps are defined for every aux, and only their guarantees use Good" (line 8852).
2. **Fixed environment.** The proof of Theorem 10.17 begins: "Fix aux and the random tape of P*. The extractor uses aux only through the maps of the structure and the reruns of P*, and never reprograms O, so aux is constant throughout" (line 8844).
   - The extractor reprograms only J: one entry (i, u) at an indexed stage, and the subtree Sub(i) at a checkpoint retry (lines 8862 to 8878).
   - Off does not read J (P1). So for a fixed message prefix, every rerun computes the same offsets, and a rerun that produces new messages computes the offsets of its own messages.
3. **Facts (F1) and (F2)** (lines 4725 to 4733). T_J(k) reads only J. Two tables that differ at one address make the same queries until the first query to it, because the O' answers are the same in both runs (aux' is fixed). The induction over queries is unchanged.
4. **Items (iv) to (viii) for a fixed aux'.** These are P7, P8, P10, P11 and P12. By P3, each map with input ξ reads offsets only at keys inside ξ.
   - Comb inputs share the stage input of c_h, which contains F_h.
   - Coll inputs share the input at α_h, which contains C_{W,h+1} and hence F_h.
   - D and Bad on a segment read offsets at keys at or before F_h. In particular, item (vii)(b) ("false claims remain false unless the answer lies in the bad set", text after (159)) conditions on a stage input that already fixes every offset of the pending claims.
5. **Claim 1 of the proof** (a certificate that fails its test has an answer in a bad set on its path). It conditions on all entries of K except K(k), which fixes T_J(k). The offsets are fixed by the messages of T_J(k) and by aux', so the conditioning is unchanged.
6. **Sampling games.** The indexed and nested games of Lemma 10.14 (Appendix E.1) concern the law of H_FS answers. These are unchanged:
   - (283), P_{0,r} ≤ E[N_r] ≤ Q + 1, counts H_FS queries only;
   - Remark 10.18 (work bits and challenge in one answer) is unchanged;
   - O' queries are not counted in Q, as for H_setup (line 1959) and H_o (lines 6345 to 6348).

So (284) holds for every fixed aux', and averaging gives (160) with the first term 0. □

### 5.3 Where a digest collision enters, compared with Lemma 10.47

**Soundness: nowhere.**
- A collision of H_dig, or of the inputs to H_off, makes two different prefixes read the same offsets.
- No item of Definition 10.16 requires different prefixes to have different offsets, or offsets to be uniform. Each item compares objects under one prefix (P3, P8).
- Proposition G1.4 holds for every aux', including environments in which collisions exist and are known to P*.
- The digest is never absorbed and never replaces a message in an H_FS key. The transcript absorbs the full messages as published, so no expansion step is needed.
- **The term added to (F) is 0.**

**Lemma 10.47 (lines 6359 to 6415) is different.**
- There the terminal blocks are replaced by their digests inside the transcript. The H_FS key contains the digest, not the block.
- Simulating Π from Π_H needs the expansion from a digest to its block to be injective and fixed when queried. The two bad events cost ε_hash of (212), whose terminal case is ε_dig(Q, Q_dig) = (C(Q_dig, 2) + 2Q·Q_dig)/2^256 (213).
- That term remains in (F), unchanged, because the published code uses last-block digests for t and e (`t_field_elems 4096`, `e_field_elems 512`).

**Completeness side only.**
- Fresh offsets per attempt need distinct H_off inputs. A collision among the honest prover's N_d digest values costs at most N_d²/2^257. N_d counts the digest steps on the real transcript and its per-attempt clones.
- completeness-final.md Lemma 1.2 counts N_d ≤ 50,721,536 < 2^25.6 from the code's absorb sites, so this term is at most 2^−205.8. It enters the completeness bound of completeness-final.md, Theorem 8.1, and not soundness. That bound is ε(M_0), below 2^−162.05 at C1, where no field challenge precedes the root loop, and below 2^−129 from the u32 plan limit alone.

### 5.4 Counterfactuals

| Variant | Effect |
|---|---|
| The key includes a message absorbed after its site, such as C_{W,h+1} | siblings read different o^(h) (`final_checks.log` part 1). The E1 envelope becomes Δ_f + \|W\| − 1, and the ℓ∞ radii become 539,400 at L2 and 130,696 at L3, outside I(sch). Excluded by R6 |
| Offsets from the sponge state (clone-squeeze) | offsets become J entries that a checkpoint retry redraws (5.1). Excluded by R6 |
| Unbounded rejection sampler | Off is not total or polynomial time for every function H_off, so the maps of P12 are not defined for every aux, which line 8851 requires. Excluded by the cap |
| The digest includes challenge values | not a break, since the challenges in a prefix are part of its stage input. Excluded because it adds nothing and would make Off depend on J |

## 6. G3: the shifted exact Euclidean norm check

### 6.1 Equations

These apply at L4 and L5. Both are on the digit-expanded route with δ_f = 2, b = b_z = b⋆ = 64, N_A = 32,768 (L4) and 16,384 (L5). The committed limbs are the digit planes of ŷ, the digits of y = z + o, stored unshifted. The offset is subtracted in three places, all on plane 0 only: z_u^Z, the claim tables, and the leaf of (90').

```
(81')  z_u^Z := Σ_{a<δ_f} b^a w^(h+1)(π(u,a)) − o_u,  u ∈ [N_A]
(82')  E'_int(ŷ) := Σ_u (z_u^Z)²;  z_u^Z mod q is coordinate u of z = G_{b,m_A} ŷ − o, the vector read by (103''), (104'')
(83')  E'_int(ŷ) = E_resp ≤ S_max  (C1 caps; canonical fixed-width encoding as published)
(84')  U'_dir := N_A (B'_0 + Σ_{a≥1} b^a B_dig,a)² = N_A · 2,111²;  the direct route only if max{U'_dir, S_max} < q
(86')  z'_0(x) := w(π(x,0)) − o_x,  z'_a(x) := w(π(x,a)) for a ≥ 1, zero padding;  p'_{t,a,a'} := Σ_{u∈I_t} z'_a(u) z'_{a'}(u)
(87')  |I_t| B'_a B'_{a'} < q/2,  B'_0 := max_{d∈A_64, o∈W} |d − o| = 63,  B'_1 := 32
(88')  E_resp = Σ_t ( Σ_a b^{2a} p̄'_{t,a,a} + 2 Σ_{a<a'} b^{a+a'} p̄'_{t,a,a'} )
(89)   N_pair unchanged
(90')  Σ_x ( P_rng(x) + ζ_norm P'_norm(x) ) = C_rng + ζ_norm C'_norm,
         P'_norm(x) := Σ_{t,a≤a'} ζ_pair^{idx(t,a,a')} 1_{I_t}(x) z'_a(x) z'_{a'}(x),  C'_norm := Σ ζ_pair^{idx} p'_{t,a,a'};
         final check at r_virt with z̃'_0(r_virt) := v_0 − õ(r_virt), z̃'_a(r_virt) := v_a (a ≥ 1)
(92)   Σ_a η^{a+1} v_a = Σ_u Σ_a η^{a+1} eq̃(r_virt, u) w(π(u,a))                (unchanged)
(93')  Σ_x ( P'_base(x) + P_bind(x) ) = C_base + C_bind,  P'_base from (125'); P_bind, C_bind from (92), unchanged
```

**Verifier's claims.**
- v_a is the prover's value for z̃_a(r_virt) (`virtual_evaluations`, one per limb).
- õ is the multilinear extension of o, placed on [N_A] in the order of π and zero elsewhere.
- At the last point r_2 of (93'), the verifier checks the last round against

  (v_W − ũ(r_2))·m_τ1(r_2) + (γ eq̃(r_virt, r_2) + ζ_bin eq̃_Ibin(r_virt, r_2))·v_W(v_W + 1) + v_W·m_bind(r_2),

  with m_bind(π(u, a)) = η^{a+1} eq̃(r_virt, u).

### 6.2 Proposition G3 [proved here]

**Statement.** Suppose:
- the range check (80) accepts;
- (87') holds;
- the verifier accepts (88'), (90') and (93').

Then, outside the published batching and sum-check errors (185), (189):

E_resp = Σ_u (G ŷ − o)_u² over Z, and E_resp ≤ S_max.

This is exactly ‖z‖²_{2,coef} for the response z that the A row reads, which is the quantity Corollaries 10.26 and 10.35(ii) use.

**Proof.**
1. **Binding.** (92) and (93') bind each v_a to the committed table: v_a = Σ_u eq̃(r_virt, u) w(π(u, a)). This is the published argument. The ordinary relation is independent of η_norm, and the binding residual has positive degree in η_norm (text after (93)).
2. **Leaf.** o and plane 0 live on the same domain in the same order, so by multilinearity the multilinear extension of z_0 − o at r_virt equals v_0 − õ(r_virt) (`final_checks.log` part 2). So the leaf of (90') evaluates the true P'_norm at r_virt.
3. **Batching.** Soundness of the sum-check (90') gives C'_norm = Σ_x P'_norm(x). Batching by ζ_pair then makes every claim p'_{t,a,a'} true in F_q, with the published (N_pair − 1)/|E| charge.
4. **Lemma 6.4'** (unique lifts).
   - (80) certifies w(π(u, a)) ∈ A_64 = [−32, 31].
   - The verifier computes o_u ∈ [−32, 31] itself.
   - So |z'_0| ≤ 63 and |z'_1| ≤ 32, and by (87') the centred lift p̄' is the integer inner product.
   - The proof in Appendix D.1 uses only these two facts.
5. **Proposition 6.5'.** Σ_a b^a z'_a(u) = z_u^Z. Expanding (z_u^Z)² bilinearly gives that the right side of (88') equals E'_int(ŷ) over Z. Comparison with E_resp ≤ S_max certifies (83').
6. **Representative.** |z_u^Z| ≤ 2,111 < q/2, so z_u^Z is the centred representative of (G ŷ − o)_u. Then ‖z‖²_{2,coef} = E'_int ≤ S_max with equality in the first step, not just the published inequality (82). □

### 6.3 Lift bounds against q at C1 [computed, part 3]

q/2 = 2,147,483,598.

| Level | block_len | (0,0): 63·63 | (0,1): 63·32 | (1,1): 32·32 | One block of N_A | Notes |
|---|---:|---:|---:|---:|---:|---|
| L4 | 4,096 | 16,257,024 | 8,257,536 | 4,194,304 | 130,056,192 | U'_dir = 146,024,726,528 ≥ q, so LimbGram |
| L5 | 4,096 | 16,257,024 | 8,257,536 | 4,194,304 | 65,028,096 | U'_dir = 73,012,363,264 ≥ q, so LimbGram |
| T | none | | | | | clear response; integer square sum < 2^45; no lift; no offset |

- The edited no-wrap limit ⌊(q/2 − 1)/63²⌋ = 541,064 exceeds the code's cap of 4,096. So block_len, the number of segments and N_pair are unchanged:
  - L4: 8 segments, N_pair 24, N^norm 26;
  - L5: 4 segments, N_pair 12, N^norm 14.
- The C1 caps are below q and below 2^31, so the published E_resp width holds.
- The reconstruction is below N_A·2,111² < 2^63.

### 6.4 The one consistent choice

Write k = (binding shifted ? 1 : 0) + (leaf subtracts ? 1 : 0).
- A shifted binding pins v_0 = z̃_0(r_virt) − õ(r_virt).
- The leaf then evaluates the multilinear extension of z_0 − k·o.
- So the check certifies ‖G ŷ − k·o‖² [computed, part 2: a real degree-3 sum-check of (90') over F_{2^61−1}].

| Binding (92) | Leaf of (90') | k | Certified | Verdict |
|---|---|---|---|---|
| unshifted | subtracts õ | 1 | ‖G ŷ − o‖² | **chosen (R7)** |
| shifted | plain | 1 | ‖G ŷ − o‖² | sound. The prover must then send v_0 − õ |
| shifted | subtracts õ | 2 | ‖G ŷ − 2o‖² | **excluded**: hypothesis C1 fails as written |
| unshifted | plain | 0 | ‖G ŷ‖² = ‖y‖² | **excluded**: as for k = 2 |

**What is wrong with k ≠ 1 [proved here; computed, parts 2 and 3].**
- **The literal hypothesis.** The rows read G ŷ − o, but for k ≠ 1 the check bounds G ŷ − k·o. That is not compatibility condition C1 of Definition 9.2 (line 3965) as written, so Theorem 10.31 and Corollary 10.26 cannot be quoted word for word. The toy shows the literal failure. Under k = 2 it accepts one response whose rows' value has ‖G ŷ − o‖² = 5,146 > S_max = 4,899. The chosen convention rejects that response, and it rejects the prover that runs (90') on z_0 − 2o whatever v_0 it sends.
- **Not a soundness attack.** Extraction (Corollary 10.26, Theorem 10.31 and P7) reads only the difference of two sibling responses. Siblings share F_h, and E0 ignores challenge values, so they read the same o^(h). Their rows' difference is G(ŷ^1 − ŷ^0) = (G ŷ^1 − k·o) − (G ŷ^0 − k·o). So ‖z^1 − z^0‖ ≤ 2√S_max for k = 0, 1 and 2 alike, and the collision radius 64·13²·S_max is the same in all three cases. Part 2 checks the identity and the bound 4·S_max on accepted sibling pairs for each k, and part 3 checks the radius against the key.
- **Withdrawn.** An earlier version of this section compared (√S_max + 32√N_A)² with the key and concluded that the extracted collision falls outside I(sch). That figure bounds a single response, and no Module-SIS instance of the reduction reads a single response. The conclusion was wrong. Part 3 now prints the figure only as a single-response bound.
- **Completeness gives no reason.** A prover and verifier that agree on any k accept honest proofs (part 2, first loop, passes for k = 0, 1 and 2). Only a mismatch rejects: part 2 shows the convention-N prover rejected by the k = 2 and the k = 0 verifier (6 of 6 each), and `completeness-final/accept_toy.log` shows the mixtures rejecting 20 of 20 honest proofs. k = 0 also inflates the honest energy by about N_A·E[o²], about 1.4% of the L4 cap, which is a cost and not a failure. [run; corrected after `referee-fixes.md`]
- **Consequence.** R7 fixes k = 1 because the quoted theorems need C1 as written. That is the only reason. Theorem F uses only k = 1, through R7, P9 and Proposition G3, and none of their proofs uses the withdrawn comparison. A soundness proof for k ≠ 1 might be possible by restating C1 for sibling differences. It is not attempted here.

## 7. G2: the query profile

### 7.1 What the schedule declares (R10)

The schedule declares:
- (λ_FS, Q_max) = (50, 2^64);
- the retry policy P_256: N = 256 root phases, 4,096 attempts per fold;
- the C1 caps.

All of these are bound into the digest.

S2 requires Q_max ≥ H_honest:

| Count | Sequential published prover | Edited prover under P_256 |
|---|---:|---:|
| E_plan ≤ 2^16 (cited input, A4) | 2^33.833 | 2^41.614 |
| E_plan < 2^32 (code-only) | 2^34.190 | 2^42.022 |

Q_max = 2^42 is therefore **not admissible** for the edited schedule under the code-only count. 2^43 is admissible with 0.98 bits of margin. 2^64 is admissible with 21.98 bits of margin.

A smaller declaration such as (71, 2^43) also satisfies S2 and S3. It depends on A4 within one bit, so it is not recommended.

### 7.2 What (195) and Theorem 10.46 give [computed, part 4]

**Inputs.**
- ε_int(sch) ∈ [2^−114.548, 2^−114.307] for both protocols.
- (195) gives λ_eff = −log2((Q_max + 1)·ε_int).
- The address sum (211) gives ε_int + Q_max·ϵ_max, with ϵ_max ∈ [4095/|E|, 4668/|E|]. The largest stage weight is the ring-reduction stage at L0 and L1. No proof-of-work credit is taken (line 4201).

**The other terms of (F) at C1.**
- Σ Adv_I: the published 35 instances, at 169.070 bits or more.
- Δ_setup: the published value.
- ε_dig at Q = 2^64: at most 2^−125 for Q_dig ≤ 2^64.

These are the same for both protocols.

| Q_max | S2, published | S2, edited (A4 / code-only) | (195): λ_eff, published = edited | Edit cost | (211): bits, both |
|---|---|---|---|---|---|
| 2^42 | yes | yes / **no** | 72.31 to 72.55 | 0 | 73.81 to 74.00 |
| 2^64 | yes | yes / yes | 50.31 to 50.55 | 0 | 51.81 to 52.00 |
| 2^80 | yes | yes / yes | 34.31 to 34.55 | 0 | 35.81 to 36.00 |
| 2^128 | yes | yes / yes | vacuous: (Q_max + 1)ε_int > 1 | 0 | vacuous |

### 7.3 The restart policy and the 7.78 bits

**At a fixed Q_max, the restart policy does not change the soundness error.** No term of (F) reads the honest prover's policy:
- ε_int, Δ_setup and I(sch) are properties of the verifier;
- Q is the adversary's count.

The policy enters only S2, so it raises the least admissible Q_max: from 2^33.833 to 2^41.614 under A4, or from 2^34.190 to 2^42.022 code-only.

**The 7.78 figure in the referee report** is log2(H(256)/H_seq) = 41.614 − 33.833 = 7.781 bits. It measures the drop in the largest claimable λ_FS when each protocol records its own least admissible Q_max:
- published: 80.47 bits at 2^33.833;
- edited: 72.69 bits at 2^41.614.

The gap is 7.83 bits under the code-only counts. At any common Q_max ≥ 2^42.022, the difference is 0.

### 7.4 A limit the edit does not cause

(189) has the terms k_ring = 4,096 at L0 and L1 over |E|. By (215), λ_eff ≤ 116 − log2(Q_max + 1) for both protocols. So (195) cannot certify the 128-bit transcript target of Table 14 at any Q_max. That target relies on the per-query proof-of-work accounting of Section 10.1, for which the stated bounds "take no credit" (line 4201). This is outside the scope of this document.

### 7.5 The table of 7.2 next to the paper's 128-bit target [read; computed, part 4]

The figures of 7.2 and the paper's 128 measure different quantities.
- **The paper's 128 is per hash query, with proof of work priced in.** Table 14 (line 10867) states a "128-bit Module-SIS and 128-bit classical-ROM transcript target". (146) (line 4349) sets g = max(0, 128 + ⌈log2 D_alg⌉ − C), so that 2^−g·D_alg·2^−C ≤ 2^−128 for each protected challenge. The code sets `TRANSCRIPT_SECURITY_BITS: u16 = 128` (akita-params `src/transcript_grinding.rs:16`), documented as a loss factor of at most 2^−128 per hash call (`src/transcript_grinding/challenge_order.rs:94-95`) [read; part 4 checks line 16].
- **The table of 7.2 is an advantage bound at a fixed query budget, with no proof-of-work credit.** The paper says so itself: "The stated bounds take no credit for proof-of-work" (line 4201), and "The budget (195) does not use this factor" (line 4395). Section 10.1's work bound is "not … a complete end-to-end security estimate" (line 9718).
- **The same numbers per query.** −log2 ε_int is 114.31 to 114.55 bits by (195), and −log2 ϵ_max is 115.81 to 116.00 bits by (211), with ϵ_max ∈ [4095/|E|, 4668/|E|]. The gap to 128 is the work predicate: 4095/|E| = 2^−116.000, and a 12-bit predicate makes it 2^−128.000 [computed, part 4]. With the weights of Remark 10.18 (line 4859), a per-query bound of 2^−128 over Q queries gives about 128 − log2 Q bits, which is 64 at Q = 2^64, for the published and the edited protocol alike.
- **The edit costs 0 bits on either scale at equal Q_max.** ε_int, ϵ_max and the work bits are properties of the verifier and the schedule, which the edit does not change (P16, P17 and 7.3). Only S2, the least admissible Q_max, moves (7.1).
- **Reading (50, 2^64).** It is not a downgrade from 128 bits. It is the same verifier on the advantage-at-fixed-budget scale. The paper requires every schedule to record a pair (λ_FS, Q_max) (line 1885), but neither the paper's text nor the code at 999b59f0 records a concrete pair for fp32 [read: a search of the paper for λFS and Qmax and of the code for those names; it agrees with referee-final.md Section 3]. A cover note to the author should say this next to the pair.

## 8. Corrections W1 to W3

- **W1** (soundness.md Lemma 2.1(c), the u_t line). The correct statement is as follows.
  - In the site T_h, V = A s, where s are blocks of w^(h).
  - w^(h) contains fold h−1's response digits. They depend on c_{h−1}, an H_FS answer drawn after the key F_{h−1}.
  - At h−1 ≥ 2, they also depend on o^(h−1) = H_off at the same digest d_{F,h−1} with the tag resp, not t.
  - Both are values of functions at inputs other than x = (d_{F,h−1}, t-tag of level h). So V is F_x-measurable on A_x, and the lemma's conclusion holds.
  - "Fixed before the nonce" was false. No soundness step uses the lemma.
- **W2** (soundness.md 3.6, lift route). The offset term is unreduced, Σ_i c_i(X) u_i(X), of degree at most 2d − 2, not "below d". The lifted residual still has degree below 2d_max, so Lemma 7.1 gives k_ring = 2d_max (P4).
- **W3** (scripts).
  - algebra_check.py's `compression` check only recomposes one digit vector. The two-offset binding chain is proved in P5 and checked by `final_checks.py` part 5, with a planted K_2 kernel vector and the inhomogeneous residual u' − u.
  - rows_check.py runs 23 checks, not 24.

## 9. Module-SIS instances and bits at C1 [computed, part 6; bits quoted from the planner]

**Inventory.**
- `pricing/security_published.txt` lists 35 instances (0 to 34). 32 of them are at 169.070 bits.
- `completeness-v2/planner/L4x1_L5x1.1_Tx1.tsv` is the C1 plan, from the planner at revision 999b59f0 plus the archived probe patch (Section 0, Sources). It reports the same bits and a schedule minimum of 169.070.
- The referee's independent core-SVP estimate with cost 0.265·b gives 174.1, 196.1 and 196.1 for the three ℓ2 instances (`referee_checks.log` part 1).

| Instances | Role | Norm bound | Bits |
|---|---|---|---:|
| 0 | root fold A (d 2048, rank 1, width 2560) | ℓ∞ 53,477,172 = 4ωΔ_f | 169.070 |
| 1 to 6 | root B, D, compression maps | ℓ∞ 7, 7, 1, 1, 1, 1 | 169.070 |
| 7 / 14 / 21 | recursive folds 0 / 1 / 2, A | ℓ∞ 507,780 / 507,780 / 126,852 | 169.070 |
| 8 to 13, 15 to 20, 22 to 27 | B, D, compression maps of folds 0 to 2 | B and D: ℓ∞ 15 (folds 0, 1), 31 (fold 2). Compression maps: ℓ∞ 1 | 169.070 |
| 28 | recursive fold 3 (L4) A, rank 7, width 256 | ℓ2² key 2^43. C1 radius 64·13²·776,026,197 = 2^42.932 | 173.840 |
| 29, 30 / 32, 33 | B, D of folds 3 and 4 | ℓ∞ 63 | 169.070 |
| 31 | recursive fold 4 (L5) A, rank 8, width 128 | ℓ2² key 2^44. C1 radius 64·13²·1,603,011,704 = 2^43.979 | 195.835 |
| 34 | terminal A, rank 8, width 128 | ℓ2² key 2^44. C1 radius 64·13²·1,135,350,370 = 2^43.481 | 195.835 |

The edit changes no instance:
- The ℓ∞ radii read Δ_f through sibling differences, in which the offsets cancel (P7).
- The B, D and compression instances read digit differences in the published alphabets (P5).
- The ℓ2 radii read S_max, which Proposition G3 certifies for the response the rows read.

L5 at C1 has 1.46% of room below the key boundary 1,626,496,490.

## 10. Attacks

**Inner offsets** (soundness.md A1 to A9).

| # | Attack | Status |
|---|---|---|
| A1 | Grind nonces or messages for favourable offsets | fails. (F) holds for every fixed aux' (P13), and each probe is a counted H_FS query |
| A2a | Choose digits after seeing u | fails. P7 extracts s with A s = t* |
| A2b | Offsets read from the proof, or fixed after α or c_h | break without R2/R6. Blocked |
| A3 | One commitment under two offsets | proof failure without R1/R3 (residual u' − u). Blocked |
| A4 | Batched or chunked openings | fails with R3. Chunking is absent |
| A5 | Offsets on an offloaded setup path | out of scope (no offloaded edge). R1 |
| A6 | Free nonce rule, backtracking | soundness unaffected. It enters S2 only, closed by R10 |
| A7 | Offset tag equal to a challenge stream | blocked by separate functions and tags (P2) |
| A8 | Lift versus quotient-free target form swapped | completeness hazard. The verifier's fixed form is sound |
| A9 | Family or version substitution | blocked by R4, R10 and PROTOCOL_VERSION 9 |

**Response offsets** (soundness-fprime.md 1 to 10).

| # | Attack | Status |
|---|---|---|
| F1 | Grind for a favourable o | fails (P13) |
| F2 | Gap between the range test on y and the cap on z | closed by R5 and Proposition G3 |
| F3 | Lift overflow through a large block | blocked: block 4,096 with margin 2^7.0 (Section 6.3), and R7 |
| F4 | Sibling offsets mismatched by a late key | blocked by R6 (Section 5.4) |
| F5 | Offsets at an offloaded fold | out of scope. R9 keeps σ_S unchanged |
| F6 | Offset fixed after α | blocked by R6 |
| F7 | Reduced versus unreduced target | completeness bug only. Realization (b) reduces automatically |
| F8 | Offset keyed without the nonce | completeness failure only |
| F9 | E_resp above q on the direct route | blocked: the direct route is inadmissible at L4 and L5 |
| F10 | Window corner \|ŷ_0 − o\| = 63 | inside (87'). No gain |

**New attacks.**

| # | Attack | Status |
|---|---|---|
| N1 | Offsets from the sponge state (clone-squeeze) | not proved sound (Section 5.1). Excluded by R6 |
| N2 | Digest that includes messages after the site | break of the ℓ∞ radii (Section 5.4). Excluded by R6 |
| N3 | Non-terminating sampler | the maps are not total for every aux (Section 5.4). Excluded by the 8-word cap |
| N4 | Double subtraction (k = 2) or none (k = 0) | not a soundness break: sibling differences cancel k·o, so the radius is unchanged. It breaks hypothesis C1 as written, so the quoted theorems do not apply word for word (Section 6.4). Excluded by R7 |
| N5 | Q_max below the honest count, for example 2^42 under the code-only count | (F) still holds for Q ≤ Q_max, but S2 fails, so the declared λ_FS would not cover provers as strong as the honest one. Excluded by R10 (2^64) |
| N6 | Adversary finds H_dig collisions | harmless: P13 holds for every aux' (Section 5.3) |
| N7 | Prover-supplied digest or offsets | the verifier recomputes both (R2). Reading them from the proof is A2b |
| N8 | Clone without its digest, or a missing nonce absorb | offsets reused across attempts: a completeness failure, or honest rejection. R6 requires cloning d |

## 11. What is and is not established

**Proved here** (with the script checks named in each step):
- P1, P3 to P10, P12, P16 and P17;
- Proposition G1.4 (Theorem 10.17 for stages that read offsets from aux', with Good equal to every environment);
- the digest-collision term 0;
- Proposition G3 and the 2×2 table, with the corrected reason for excluding k ≠ 1 (Section 6.4: the literal hypothesis C1, not a radius outside I(sch) and not completeness);
- the identity of the two bounds at every Q_max;
- the role of the restart policy;
- W1 to W3.

**Quoted and not re-proved** (hypotheses checked in the step named):
- Section 7: Lemma 7.1, Lemma 7.3 and Theorem 7.4 (P4).
- Appendix D.1: Lemma 6.4 and Proposition 6.5 (P9).
- Section 10:
  - Lemma 10.2 and Lemma 10.14 (P13);
  - Theorem 10.17 (P13);
  - Lemma 10.20 (P16);
  - Lemma 10.23 (P6);
  - Corollaries 10.25, 10.26 and 10.35 (P8, P9);
  - Lemma 10.28 (P8);
  - Proposition 10.29 (P11);
  - Theorem 10.31 and Corollary 10.32 (P7);
  - Lemma 10.34 (P9);
  - Theorem 10.36 and Lemma 10.37 (P17);
  - Lemma 10.42 (P10);
  - Proposition 10.44 (P12);
  - Theorems 10.45 and 10.46 (P14);
  - Lemma 10.47 (P15);
  - Corollary 10.48 (Section 7).
- Elsewhere: Definition 9.2 (P14), Figures 4 and 5 (P3, P4), and the bound (36) on Δ_setup.
- The Module-SIS bit estimates come from the planner. The referee cross-checked them independently.

**Out of scope at this schedule.** The edit is specified and proved for the direct schedule only.
- Setup-offloaded schedules (`fp32_dense_recursive`, Lemmas 9.1 and 10.39 with offset partial openings).
- Chunked folds (Section 11, Theorem 11.2 with primed aggregate rows).
- Schedule families (Theorem 10.52) beyond the digest requirement R10.
- The quantum random-oracle model.
- Completeness, which is completeness-final.md's subject (Theorem 8.1), and completeness for adaptive requests (F3).
- Proof-of-work-credited security (Section 10.1).
- Any implementation: the code edits, R7's verifier bound, the test vectors and the verifier timing.

**Implementation status.**
- F′ and P_256 are not implemented. Every code citation in this document supports the unedited protocol that F′ inherits. The side digest, the offsets, the primed rows and R7 exist only in this document, in completeness-final.md and in the toys.
- The toys (`final_checks.py` parts 1, 2 and 5, `soundness-fprime/rows_check.py`, `completeness-final/accept_toy.py`) cover one fold over small rings or fields. None runs a schedule or a C1 parameter set.
- The planner figures come from revision 999b59f0 plus the archived probe patch, which is neutral at factor 1.0 (Section 0, Sources).

**Assumed.**
- A1: the paper's random-oracle model for H_FS, H_setup and H_o.
- A2: H_dig and H_off independent of H_FS. These are three Keccak-based functions, and their independence rests on domain separation. No indifferentiability or joint domain-separation statement is proved, and no sponge-state collision term is carried for H_FS, as in the paper (Section 0, G4).
- A3: Module-SIS hardness at the planner's estimates.
- A4: the cited honest counts. They enter S2 only, and at 2^64 they hold with 21.98 bits of margin.

**Not established, and not caused by the edit.** A 128-bit Fiat-Shamir level under (195) for either protocol (Section 7.4).

## 12. Files and reruns

| Path | Content |
|---|---|
| `offset/soundness-final.md` | this document |
| `offset/soundness-final/final_checks.py`, `.log` | 69 checks, exit 0 (`python3 -I final_checks.py > final_checks.log`). Parts: (1) offset derivation, and the domain strings extracted from the Akita, jolt-transcript and spongefish sources against the edit's tags; (2) toy shifted norm check with a real sum-check, four conventions, the literal C1 failure under k = 2, the k-independent sibling difference, and the honest prover rejected under k ≠ 1; (3) C1 lift bounds and the ℓ2 radii against the keys; (4) the ε_int bracket, (195), (211), S2, the 7.78 bits, and the per-query figures of 7.5; (5) compression chain; (6) Module-SIS inventory. It reads the pristine sources under `~/.cargo` |
| `offset/fixes-final/CHANGES.md` | the change list for referee-final.md |

Rerun on 2026-12-24 after the referee-final fixes: `final_checks.py`, exit 0. Earlier on 2026-12-24, all with exit 0:
- `soundness/cost.py`, `soundness-fprime/rows_check.py`, `soundness-fprime/sis_fprime.py`, `soundness-fprime/qmax.py` and `referee-soundness/referee_checks.py`: output byte-identical to their stored logs;
- `soundness/algebra_check.py`: it has no stored log.
