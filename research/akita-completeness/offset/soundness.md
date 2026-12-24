# Variant Q: soundness

This note covers the soundness half of variant Q for the Akita PCS (ePrint 2026/1983). Variant Q is one change. Wherever the recursion decomposes a Z_q value into digits for the next witness, the prover decomposes `x + u mod q`, where `u` is a public uniform offset. The verifier adds the matching public term to the row that recomposes those digits. The response `z` is not offset.

The paper text is `refs/akita.txt`. Line numbers below refer to that file. The schedule is `fp32_dense` with final 30:1 (q = 2^32 - 99 = 4294967197, E = F_{q^4}, 73,231 proof bytes). Its parameters come from `offset/pricing/security_published.txt`.

Labels used on each claim:
- **[proved here]**: the proof is given in this note, and the scripts below check it where they can.
- **[quoted]**: taken from the paper unchanged.
- **[argued]**: a reasoned case with a named gap in Section 5.
- **[not proved]**: open.

Scripts, run with `python3 -I`:
- `offset/soundness/algebra_check.py` checks every row identity, the extraction, the lift and kernel forms, and attacks A2' and A3 on a toy ring (q = 12289, d = 16). All 17 checks pass.
- `offset/soundness/cost.py` rebuilds each successor witness from its segments and counts the offsets and verifier operations. Its output is in `offset/soundness/cost.log`. All six rebuilt witness lengths equal the published lengths.

## Verdict

Variant Q is **sound with named repairs**. The knowledge error is identical to the paper's bound (210). The repairs only restrict where offsets apply and how they are derived:

- **R1.** No offsets on the root application commitment or on registered setup commitments. Root offsets, if ever wanted, must be keyed by the commitment handle alone.
- **R2.** H_off is a separate oracle in aux, and it is never programmed. The verifier recomputes every offset from a key that precedes the payload and every challenge that tests the row.
- **R3.** Offsets use canonical indexing, independent of chunking and batching. Each successor commitment is keyed at its one creation site.
- **R4.** The schedule digest binds the offset profile.

They cost no proof bytes, and the MSIS inventory is unchanged.

## 1. Specification

### 1.1 Offset oracle and sampling

- `Off(x, n)` returns n elements of Z_q from `H_off(x)`, with input `x = (K, l)`.
  - `K` is a message key in the sense of Lemma 10.14(ii): the encoding of the absorbed messages up to the site, not of challenges.
  - `l` is a tag: (schedule digest, level h, group g or `fold`, object), where object is one of `e`, `H1`, `H2`, `t`, `F1`, `F2`.
- Sampling reads 32-bit words and accepts w < q. The result is exactly uniform. The expected cost is 1 + 99/2^32 words per element. [proved here]
- **Oracle.** H_off is independent of H_FS and H_setup, and it sits in the aux oracle set O of Theorem 10.17 (repair R2).
  - Recommended realization: `XOF_off(dst_off || D(K) || l)`. Here `D(K)` is a collision-resistant digest of the message encoding, kept beside the sponge, and `dst_off` is a domain string that no other hash uses. [argued]
  - A clone-squeeze realization (`sponge_fingerprint`, `crates/akita-transcript/src/proof_stream.rs:912`) would make the offsets H_FS outputs instead. See G1.
- **Indexing.** `u_e` is indexed by the coordinate tuple (g, c, i, t, u) of (100) (line 3244), without the digit index. The indexing does not depend on chunk or batch boundaries (repair R3).
- The verifier recomputes every offset. The proof carries none, so proof size changes by +0 bytes.

### 1.2 Derivation sites

Each fold has two sites. Level h's rows live on the successor witness w^(h+1). They are tested at the consuming fold's α (or by the terminal for h = 5) and batched by τ1 (line 5647).

**Site T_h (h ≥ 1): the successor commitment C_{W,h} to w^(h).**
- **Key:** the stage key through fold h-1's proof-of-work nonce. The site comes before C_{W,h} is computed or absorbed.
- **Prover steps:**
  1. `t̂ = G^{-1}_{b_open}(A s + u_t)`.
  2. If C_{W,h} is compressed: `û_1 = G^{-1}_{-2}(B x + u_F1)` for each slice x of t̂.
  3. `ξ_2 = G^{-1}_{-2}(F_1 û_1 + u_F2)`.
  4. Commitment `p = F_2 ξ_2`. This value depends on the offsets, which is why the site precedes the absorb.
- **Lengths:**
  - `u_t`: B_h · n_A · d_A.
  - `u_F1`: S_B · n_B · d_B.
  - `u_F2`: 128 (rank-1 F_1 output at d = 128).
- The t̂ and F digits go into w^(h+1) (line 2606: t̂ in fold h's witness is the incoming commitment's digits).

**Site E_h (h ≥ 0): fold h's partial openings.**
- **Key:** the stage key through the last prover message before the opening payload v_pub^(h), and after fold h's opening challenge. That last message is:
  - at L0: the preamble and application messages;
  - at L1: L0's handoff vW (and sρS on an offloaded edge);
  - at L2 to L5: the tensor-reduction message ṽ.
- **Prover steps:**
  1. `ê = G^{-1}_{b_open}(e + u_e)`.
  2. `v = D ê`.
  3. If D is compressed: `v̂_1 = G^{-1}_{-2}(v + u_H1)` and `ξ_2 = G^{-1}_{-2}(H_1 v̂_1 + u_H2)`. v_pub carries the resulting image.
- **Lengths:**
  - `u_e`: B_h · d_op, where d_op = 4·d_car on PACK levels and d_A on ET levels.
  - `u_H1`: n_D · d_D.
  - `u_H2`: 128.

Within a site, tags are derived in the order `e, H1, H2` and `t, F1, F2`. Each later value depends only on earlier tags.

Per-level instantiation (lengths in Z_q elements, from `cost.log`):

| Level | Mode, row route | T_h objects | E_h objects | Rows changed (on w^(h+1)) |
|---|---|---|---|---|
| Root commit | before any transcript | none (R1) | none | none |
| L0 | PACK, quotient lift | none: incoming commitment is the root | u_e 262,144; u_H1 256; u_H2 128 | (102'), (100'), (106'), (47') for H. (104), (105) unchanged |
| L1 | PACK, quotient lift | u_t 225,280; u_F1 1,024; u_F2 128 | u_e 56,320; u_H1 256; u_H2 128 | (102'), (100'), (104'), (105'), (106'), (47') for F and H |
| L2 | ET, quotient-free | u_t 38,400; u_F1 256; u_F2 128 | u_e 3,840; u_H1 256; u_H2 128 | (103'), (101'), (104'), (105'), (106'), (47') for F and H |
| L3 | ET, quotient-free | u_t 12,288; u_F1 256; u_F2 128 | u_e 1,536; u_H1 256; u_H2 128 | same as L2 |
| L4 | ET, quotient-free, raw B and D | u_t 7,168 | u_e 1,024 | (103'), (101'), (104') |
| L5 | ET, quotient-free, raw B and D | u_t 7,168 | u_e 896 | (103'), (101'), (104') |
| T | terminal, values in the clear | none | none | none new. The terminal tests L5's primed rows |

The direct schedule `fp32_dense` has no setup-offloaded edge. The recursive schedule `fp32_dense_recursive` offloads the L0 to L1 edge. There, the setup group's partial openings get `u_e` at E_1 like any other group, through the shared D path. Its t̂ and F digits get no offsets (R1, Section 1.5). [argued, G10]

### 1.3 Verifier rows

Each change keeps the paper's left side and moves a public term to the right. Here G is the opening gadget, G_{-2} the negative-binary gadget, and `Pack` the coefficient-packing embedding that the paper's Ĝ applies to digits.

- **(104') inner consistency:** `Σ_i c^A_i G t̂_i = A G ẑ + Σ_i c^A_i u^t_i`. This replaces t_i = G t̂_i by t*_i := G t̂_i - u^t_i. It applies at L1 to L5. L0 keeps (104), because the root t̂ has no offset.
- **(105') outer:** `B x_σ - G_{-2} û_{1,σ} = -u_{F1,σ}`, for compressed C_{W,h}.
- **(106') opening:** `D ê - G_{-2} v̂_1 = -u_H1`, for compressed D.
- **(47') compression:** `K_1 ξ_1 - G_{-2} ξ_2 = -u^(2)`, with (K_1, u^(2)) = (F_1, u_F2) or (H_1, u_H2). (48) `K_2 ξ_2 = p` is unchanged.
- **(102') packing fold evaluation:** `Σ_i c_i (Ĝ ê_i - Pack(u^e_i)) = L(G ẑ)`.
- **(103') ET fold evaluation:** `Σ_i c_i (G ê_i - u^e_i) = aᵀ G ẑ`.
- **(100') packing scalar row** (line 3244, used on PACK levels per line 3352): the left side is unchanged. The target v_root becomes `v_root + Σ_{g,c,i,t,u} ω^(100)_{g,c,i,t,u} u^e_{g,c,i,t,u}`. Here ω^(100) is the product of ϑ, eq(r_blk), eq(r_tail) and β_t that (100) puts on the recomposed value Σ_l b_l ê_{g,c,i,l,t,u}.
- **(101') ET scalar row** (line 3252): the target becomes `v̄_root + Σ_{g,c} ϑ_{g,c} θ_g ω_{Tr,g}(u^e_{g,c})`. These are the same post-payload weights (line 5138).

**Evaluation at α, lift route (L0, L1).**
- Lemma 3.4 (line 1542) and quotient lifting (line 3390) take degree-below-d representatives over Z_q[X].
- In the lift forms (113), (114) and (115), replace [t_i](α) by [G t̂_i](α) - u^t_i(α), [e_i](α) by [G ê_i](α) - u^e_i(α), and each compression image likewise.
- As polynomials over Z_q of degree below d, [G t̂_i](X) - u^t_i(X) = t_i(X). The unreduced products are therefore those of the unmodified protocol. So:
  - The honest quotients are unchanged.
  - The target degree is at most 2d - 2, so k_ring = 2d_max (Lemma 7.1) holds.
  - [proved here; toy check `lift (114')`]

**Evaluation at α, quotient-free route (L2 to L5).**
- The residual (120) (line 3526) gets the reduced offset term. Y_r(α) becomes `Y_r(α) + Σ_i Σ_j u_{i,j} κ_{c_i,α}(j)`, with κ from (117) (line 3491) and c_i in place of A. Line 8551 already routes public multipliers through these kernels.
- Rows whose offset has no ring multiplier, namely (105'), (106') and (47'), use κ_{1,α}(j) = α^j.
- The kernel satisfies `κ(j+1) = α κ(j) - c_{d-1-j}(α^d + 1)`.
- k_ring = d is unchanged.
- [proved here; toy check `quotient-free kernel`]

The setup scan σ_S and Stage 3 are unchanged, because no offset multiplies a setup entry. [proved here, by inspection of the rows above]

### 1.4 Verifier cost

These are counts, not timings. Each u_e enters two rows (fold evaluation and scalar). Each other offset enters one row.

| Level | Draws | XOF KiB | E×K macs = 2n_e+n_t+n_F+n_H | E×E (upper bound) | Setup scan | macs/scan |
|---|---|---|---|---|---|---|
| L0 | 262,528 | 1,026 | 524,672 | 5,120 | 5,242,880 | 0.100 |
| L1 | 283,136 | 1,106 | 339,456 | 2,378 | 524,288 | 0.647 |
| L2 | 43,008 | 168 | 46,848 | 3,968 | 1,310,720 | 0.036 |
| L3 | 14,592 | 57 | 16,128 | 1,664 | 524,288 | 0.031 |
| L4 | 8,192 | 32 | 9,216 | 1,152 | 229,376 | 0.040 |
| L5 | 8,064 | 32 | 8,960 | 1,024 | 131,072 | 0.068 |
| T | 0 | 0 | 0 | 0 | 131,072 | 0 |
| Total | 619,520 | 2,420 | 945,280 | 15,306 | 8,093,696 | 0.117 |

- The E×E column is an upper bound: powers of α, the c_i(α) values and kernels. The quotient-free verifier may already compute some of these kernels.
- **Time estimate:** about 2 to 6 ms, or +5% to +20% of Table 5's 32.2 ms direct verify at 2^35 bits (line 7213). This is estimated, not measured (G7).
  - The XOF is about 2.4 MiB. With the default Keccak sponge (`crates/akita-transcript/src/lib.rs:53`) that is a few ms. A dedicated fast XOF for H_off would cut it.
  - The macs are 0.117 of the setup-scan length.
  - Offloading shrinks σ_S but not the offset work, so the relative overhead is larger on `fp32_dense_recursive`. It is not computed (G10).
- **Asymptotics:** per level, the offset work is at most the level's setup-scan length (largest ratio 0.647, at L1). It is O(B_h · n_A · d_A), so the verifier stays in the same class as Theorem 9.3 (R3). [argued]
- **Prover:** 619,520 draws and the same number of additions. Commitment and proof sizes are unchanged.

### 1.5 Where the edit does not apply

The rebuilt witnesses split as follows (`cost.log`):

| Witness | Length (= published) | Offset digits | Un-offset non-response digits | Response |
|---|---|---|---|---|
| w^(1) | 57,546,368 | 2,895,872 | 23,193,216 | 31,457,280 |
| w^(2) | 3,908,608 | 2,301,952 | 33,792 | 1,572,864 |
| w^(3) | 755,712 | 362,496 | 0 | 393,216 |
| w^(4) | 252,416 | 121,344 | 0 | 131,072 |
| w^(5) | 114,688 | 49,152 | 0 | 65,536 |
| w^(6) | 81,152 | 48,384 | 0 | 32,768 |

The edit does not apply to these:

- **Root application commitment** (23,068,672 t̂ digits, 40.1% of w^(1), and 69,632 F digits).
  - These are formed at commit time, before any transcript (Section 4.6, line 2606).
  - Repeated handles compare them across groups and points, and Theorem 10.45 compares root commitments (line 6248).
  - A transcript-keyed offset is impossible here, and a group- or point-keyed one breaks the comparison (A3). Only a handle-keyed offset would be sound (R1).
- **Root source decomposition** (full-field f into 5 base-2^7 digits): it is not part of any successor witness.
- **Quotient digits at L0 and L1** (54,912 in w^(1), 33,792 in w^(2)): these are decomposed Z_q values that variant Q, as briefed, omits.
  - Offsetting them would be sound by the substitution of Section 1.3: replace [Q] by [G Q̂] - u_Q in the lift forms, keyed at E_h.
  - Flagged for the completeness half.
- **Registered setup commitments' t̂ and F digits** (offloaded schedules): Lemma 9.1 and Lemma 10.39 compare each occurrence with the canonical reference (162) and (163) (lines 4904 to 4909). A per-occurrence offset would break that comparison (A5, R1). Their partial openings are offset.
- **Terminal and the L5 to T inner state:** z (16,384 coordinates), e (512 field elements) and t (4,096 field elements) are sent in the clear. Nothing is decomposed.
- **Response z:** excluded by the variant. Its recomposition, the A z row, the norm check and the admitted interval are as published.
- **Raw images at L4 and L5:** B t̂ and D ê are sent as values and never decomposed.

**Status of the earlier review's leads under variant Q:**
- Independent offsets: holds per candidate (Lemma 2.1).
- e after the opening challenge and before the payload: holds.
- t after the previous nonce and before the commitment absorb: holds.
- "Compression at the same point as e": holds for the H chain only. The F chain of C_{W,h} must sit at T_h, because p depends on u_F. At E_h the honest prover could not form p.
- Offsets bound to the commitment across occurrences: holds, realized by R1 and R3.
- Response-offset items: do not apply.

## 2. Independence lemma

**Setting.**
- H_off is a uniformly random function on derivation inputs, independent of (S, H_FS, H_setup).
- The honest request ρ (statement, witness, prover coins) is independent of H_off.
- A *candidate prover* P_σ is the honest prover with a fixed private-choice rule σ. It queries H_off only at its own sites, in order, and every choice it makes is a function of (S, H_FS, ρ) and the H_off values it has already queried.
- A prover that examines the offsets of several nonces and keeps one, or backtracks after an offset failure, is a selection among candidates, not a candidate.

**Lemma 2.1 (per-candidate independence).** [proved here]

Fix a derivation input x with length n_x. Let A_x be the event that P_σ reaches the site of x, and V_x the vector it then decomposes as V_x + u_x. Let F_x be the σ-algebra generated by (S, H_FS, ρ, (H_off(y))_{y ≠ x}). Then:

1. A_x is in F_x, and V_x is F_x-measurable on A_x.
2. On A_x, u_x = H_off(x) is uniform on Z_q^{n_x} and independent of F_x.
3. For every set Bad, `P[A_x and (V_x, u_x) ∈ Bad] ≤ sup_V P_u[(V, u) ∈ Bad]`.
4. Over sites x_1, ..., x_m, the probability that some site is bad is at most `Σ_j sup_V P_u[Bad_j]`.

**Proof.**
- **(a) Placement.** By Section 1.2, x's key K ends before the first prover message that depends on digits of V_x + u_x: v_pub^(h) for u_e and u_H, and C_{W,h} for u_t and u_F.
- **(b) Freshness.** Message keys strictly extend from stage to stage, and tags are distinct within a site. So P_σ first queries x at its site, and every earlier H_off query is at some y ≠ x.
- **(c) Measurability.** V_x is computed from data available at the site:
  - u_e: V = e, from w^(h) and the opening challenge, both before E_h.
  - u_t: V = A s, from the blocks of w^(h), all fixed before fold h-1's nonce.
  - u_H1: V = D ê, which depends on u_e.
  - u_H2: V = H_1 v̂_1, which depends on u_H1.
  - u_F1: V = B t̂, which depends on u_t.
  - u_F2: V = F_1 û_1, which depends on u_F1.

  Each dependency is an H_off value at an input other than x. By (b) and the candidate condition, the run up to the site is a function of F_x-measurable quantities. This gives (1).
- **(d)** A random function's value at x is uniform and independent of its other values and of independent objects. This gives (2). Item (3) follows by conditioning on F_x, and (4) by the union bound over sites.

**Circularity check.** [proved here unless marked]
- **u_t^(h) and C_{W,h}:** C_{W,h} depends on u_t and u_F, and T_h precedes C_{W,h}. There is no cycle as long as fold h-1's nonce does not cover C_{W,h}. That is the paper's stage order; it is not checked against the code (G3). [argued]
- **u_e^(h) and v_pub^(h):** v_pub depends on u_e and u_H, and E_h precedes it. ṽ precedes E_h and does not depend on u_e.
- **Quotients:** their values do not depend on any offset (Section 1.3, lift route), and they are not offset.
- **Response z:** depends on s and c only.
- **Nonce of fold h:** under a candidate rule it precedes T_{h+1} and does not read H_off(T_{h+1}, ·).

**Flags for the completeness half.**
- **F1. Selection.** The free nonce rule, including backtracking to re-pick an earlier nonce, can make the selected path depend on its own offsets. Conditioned on the selected path, u_x need not be uniform. The lemma bounds each candidate. Completeness needs a union bound over the candidates actually examined (Def 10.8, Lemma 10.7 style), and therefore a cap on probes. [not proved]
- **F2. Un-offset regions.** The lemma says nothing about the regions in Section 1.5: 23,193,216 digits of w^(1) and 33,792 of w^(2), plus setup digits on offloaded schedules.
- **F3. Adaptive request.** If ρ is chosen with access to H_off, (2) fails only if the chooser queried x itself. Every site key contains an H_FS challenge drawn after ρ is fixed: E_h follows the opening challenge, and T_h follows fold h-1's challenges and nonce. So the loss is at most the chooser's H_off query count times the largest probability of guessing that challenge. [argued]

## 3. Soundness theorem

**Theorem 3.1.** Fix any function H_off, and assume repairs R1 to R4. The fp32 direct schedule with the edit of Section 1 is knowledge sound for the paper's relation, with the same opened polynomial and the same root commitment. Its knowledge error is

`(Q + 1) ε_int(sch) + ∆setup + Σ_{I ∈ I(sch)} Adv_I(B_I)`   (210), line 6294.

Here ε_int(sch) from (189) to (195), ∆setup and I(sch) are the paper's: 35 SIS instances, the minimum 169.07 bits at the root A. Q counts H_FS queries only.

Labels: proved here relative to the quoted lemmas for 3.1 to 3.7, and argued for 3.8 to 3.12.

| | Paper | Variant Q |
|---|---|---|
| Knowledge error | (210) | (210), the same expression |
| ε_int(sch) | (189) to (195) | identical numerators and k_ring (3.6) |
| I(sch) | 35 instances, min 169.07 bits | identical (3.2, 3.5) |
| Q | H_FS queries, nonce probes included | identical. H_off queries are aux, like H_o and H_setup |
| Extractor and B_I time | paper | paper plus O(619,520) offset work per transcript |

No step below uses the distribution of the offsets. Every use is either "the same offset on both sides of a comparison" or "a public constant fixed before the challenge that tests it". Uniformity of u matters only for completeness.

### 3.1 Timing of the constants [proved here]

Every primed row is affine in the witness. Its offset constant is a function of the key of a prefix that all compared transcripts share. That prefix precedes:
- the fold challenge c_h, so siblings in Theorem 10.31 agree;
- ϑ and τ1, since E_h precedes v_pub and ϑ follows v_pub;
- α_{h+1}, since T_h and E_h precede C_{W,h+1};
- the checkpoint input of Proposition 10.44.

The relation R^{Q,(h+1)} is the paper's R^(h+1) with the primed rows. It reads its offsets from aux at keys fixed by the instance and prefix, which Definitions 10.15 and 10.16 allow [quoted].

### 3.2 Compression binding chain, Lemma 4.3' [proved here]

Take two openings ξ, ξ' of the same p under the same offsets (u^(1), u^(2)).
- From (48), K_2 ξ_2 = K_2 ξ'_2. So either ξ_2 ≠ ξ'_2, which is a K_2 collision of the paper's norm, or ξ_2 = ξ'_2.
- In the second case (47') gives K_1 ξ_1 = G_{-2} ξ_2 - u^(2) = K_1 ξ'_1. So either a K_1 collision, or ξ_1 = ξ'_1.
- In that case x = G_{-2} ξ_1 - u^(1) = x'.

The offsets cancel at each step because the same constant is subtracted on both sides. Differences are differences of digits in the same alphabets, so the collision norms and instances are the paper's. Under different offsets the chain ends at G ξ_2 - u = G ξ'_2 - u'. That is an inhomogeneous target, not an MSIS instance in I(sch). The toy check `compression` covers this.

### 3.3 Algebraic decommitment, weak opening and weak binding: Definitions 10.21', 10.22', Lemma 10.23' [proved here]

Replace each G t̂ in Definitions 10.21 and 10.22 by t* := G t̂ - u_t.

The proof of Lemma 10.23 (lines 5209 to 5210) builds z_A = ι(c̄')ι(c̄)s - ι(c̄)ι(c̄')s' and shows A z_A = 0. It uses only that both weak openings decommit the same image. With t* common to both openings, the identity and the norm bound are unchanged. With two different offsets, A z_A = c̄ c̄' (u' - u), which is not zero in general (toy check `A3`). So Lemma 10.23' holds for openings under equal offsets.

### 3.4 Source uniqueness, Corollary 10.25' [proved here relative to φ^off; the call-site list is argued]

Extend the node profile φ to φ^off = (shape, public data, offsets). Corollary 10.25 (lines 5244 to 5262) then holds whenever φ^off(ν) = φ^off(ν'), with the proof of 3.3.

The paper invokes it in four places, and each has equal offsets:
1. **Siblings under one folding child.** The prefix is shared, so the keys T_h and E_h are equal.
2. **Checkpoint certificates with the same input at α** (line 6172). The offsets are aux values at keys inside that input (needs R2).
3. **Repeated root handles** (Theorem 10.45, line 6248). There are no root offsets (R1).
4. **The setup reference** (line 5254, (162)). There are no setup t and F offsets (R1). This case also uses no opening-side data, so the offset partial openings do not enter it.

The list comes from reading Sections 9 and 10 (G2).

### 3.5 Range and norm checks [proved here, plus quoted]

**Range (Section 6.1, (80)).**
- Offset digits use the same alphabets A_{b⋆}. Negative-binary digits stay in {-1, 0} with the binariness of Remark 6.2.
- Every opening base covers Z_q: b^δ is 2^33 at L0, 2^32 at L1 and L2, 2^35 at L3, and 2^36 at L4 and L5 (`security_published.txt` lines 142 to 1182). 2^32 > q. Negative binary with δ = 32 covers 2^32 residues.
- So the check, its soundness use (membership only), and the difference norms are unchanged.
- The paper already decomposes full-range values (t and e are not short), so digit counts do not change. The rebuilt witness lengths confirm this.

**Norm (Section 6.2).**
- The check covers ẑ only, and ẑ is not touched. Lemmas 6.3 and 6.4, Proposition 6.5, Lemma 10.34 and Corollary 10.35 apply verbatim [quoted].
- The collision radii depend only on digit alphabets and the ẑ interval. So the instances in I(sch) are unchanged, including the A radius of (244) for chunking.

### 3.6 Interactive error: Theorems 10.36 and 10.40, Lemmas 10.37 and 10.42 [proved here]

The bad sets count challenge values for which a check passes while its relation fails.
- **Lift route.** The failure polynomial is M̃(X)w̃(X) - h̃(X) - õ(X) - Q(X)(X^d + 1), where õ has degree below d and is fixed before α (3.1). The degree bound 2d - 2, the k_ring = 2d_max of Lemma 7.1 and the d_max of Theorem 7.4 are unchanged.
- **Quotient-free route.** The added term is a fixed element of E for each α-independent offset set. The residual (120) keeps degree below d in α.
- **Batching (τ1, ϑ).** The number of batched rows and the challenge spaces are unchanged.
- **Tree.** The extraction tree's shape is unchanged.

So the numerators in (189) to (195) and the bad-set sizes of Lemma 10.42 are identical, and ε_int(sch) is identical.

### 3.7 One-fold extraction: Theorem 10.31' and Corollary 10.32 [proved here]

Two accepting branches share the prefix through fold h's payload and differ in the fold challenge.
- They have the same t̂. It is bound to C_{W,h} through the B and F chain with the shared u_F (3.2).
- They have the same ê. It is bound to v_pub through the D and H chain with the shared u_H.
- They have the same u_t and u_e, since T_h and E_h precede c_h.

Set t*_i := G t̂_i - u^t_i and e*_i := G ê_i - u^e_i. Each branch's (104') and (102')/(103') rows are then the paper's rows with t_i ↦ t*_i and e_i ↦ e*_i. The subtraction at lines 5476 to 5514 is linear and uses only that t_i and e_i are common to both branches. It yields c̄ t*_i = A ι(c̄) s_i and the matching fold-evaluation identity. The extracted s* satisfies A s* = G t̂ - u_t (Definition 10.21') and evaluates to e*.

The exact branch relation and Corollary 10.32 carry over with the same substitution. The toy check `sibling extraction` recovers the honest block.

### 3.8 Terminal: Lemma 10.28 and Proposition 10.29 [argued]

- Lemma 10.28 (tensor reduction) concerns ṽ, which is not decomposed. It is unchanged.
- Proposition 10.29 extracts w^(6) from values in the clear. The rows it must establish are L5's primed rows, whose constants were fixed at E_5 and T_5. The terminal decomposes nothing.

I did not redo the proof line by line (G6).

### 3.9 Checkpoints: Proposition 10.44 [argued, needs R2]

The collision step says that two certificates with the same input at α contain the same successor payload (line 6172). The successor payload's rows contain offsets.
- With H_off in aux, fixed across all runs, the same input gives the same keys, the same offsets and the same rows, and the step holds.
- If offsets were H_FS outputs that a rerun may resample, two runs that agree on the transcript could disagree on the offsets, because offsets are never sent. The step would then fail.
- The alternative is to make offsets verifier messages in the interactive protocol. That adds stages and changes the stage encoding, so it is not chosen.

### 3.10 Root binding (Theorem 10.45) and setup offloading (Lemmas 9.1, 10.39) [argued, needs R1]

- Theorem 10.45 compares root commitments across occurrences (line 6248). Lemma 10.39 compares each setup occurrence with the canonical reference (162) and (163). The reference radius is set at line 3902, and the successor opening is compared at line 8732.
- R1 keeps these objects free of offsets, so both comparisons are the paper's.
- The offset partial openings of a setup group are opening-side data, which the reference comparison does not use (line 5254).

### 3.11 Fiat-Shamir: Theorem 10.46, Lemmas 10.47 and 10.20, Theorem 10.17 [argued]

- **Theorem 10.17, Definitions 10.15 and 10.16:** aux = (z, O) is never reprogrammed, and relations may read it [quoted].
- **H_off in O.** H_off is added to O on the same terms Lemma 10.47 uses for the digest oracles H_o: independent of S, publicly evaluable, never programmed.
- **Stage encoding.** Offsets are not absorbed into the transcript sponge. The message keys, stage encoding and challenge streams are the paper's.
- **Query count.** Q counts H_FS queries, including nonce probes (line 1886, lines 4335 to 4339). It is unchanged.
- **Address sum.** (211) (line 6299) ranges over the addressed challenge streams, and offsets are not among them.
- **Hash instantiation.** Line 6372 (bounds hold for Π^H) carries over with H_off as one more aux oracle.
- **Lemma 10.20.** B_I samples aux itself, independently of the embedded MSIS matrix. It now also lazily samples H_off, at polynomial extra cost.

### 3.12 Schedule families (Section 10.4) and chunking (Section 11) [argued]

**Families.** The offset profile changes the relation. Two family members that differ only in offset profile must not share a schedule digest (R4). With R4, Section 10.4 is unchanged.

**Chunking** (Proposition 11.1, Theorem 11.2, Corollary 11.3, lines 6836 to 6970).
- With canonical indexing (R3), each chunk's rows gain that chunk's offset terms.
- The aggregate rows (227) to (231) gain the sum of those terms, which is the aggregate public term.
- Theorem 11.2's subtraction on the aggregate A and fold-evaluation rows goes through with t* and e* as in 3.7.
- Lines 6955 to 6963 keep (210), with only the A radius enlarged per (244). The offsets never enter a difference, so (244) is unchanged.

## 4. Attacks

Each attack below either fails or names the repair that blocks it. The toy checks use `algebra_check.py`.

**A1. Grinding u. Fails.**
- The adversary varies messages or nonces to reach favorable offsets.
- Theorem 3.1 holds for every fixed H_off, so no offset value helps.
- Each new key costs H_FS queries (nonce probes included), which Q already counts.

**A2. Choosing u after seeing the value.**
- **(a) Adversary picks the value or digits after learning u. Fails.**
  - Writing t̂ = G^{-1}(t_target + u) is just a commitment to t_target, and 3.7 extracts s with A s = t_target.
  - Digits need not be canonical, since binding goes through MSIS on digit differences (3.2).
- **(b) Offsets read from the proof, or fixed after α or after c_h. Break without R2.**
  - Toy check `A2'`: an offset chosen after α satisfies the evaluated row while the ring row is false.
  - An offset derived after c_h differs between siblings. The subtraction of 3.7 then leaves Σ c_i u_i - Σ c'_i u'_i and fails. This is a proof failure; no attack was constructed.
  - Repair: the verifier recomputes from keys inside the shared prefix (R2, Section 1.2).

**A3. One commitment under two offsets. Proof failure without R1 and R3.**
- If one commitment is used under offsets keyed by use site (group, point or stage), two openings give A(s - s') = u' - u. Toy check `A3`: the residual is u' - u, not a kernel vector.
- Corollary 10.25 and Theorem 10.45 then no longer reduce to MSIS. Reusing one t̂ under two offsets is also impossible for the honest prover.
- Repair: an offset belongs to the commitment's single creation site (T_h for C_{W,h}), or there is none (root and setup, R1). Each successor commitment is created once and consumed by one fold.

**A4. Batched and chunked openings. Fails with R3.**
- ϑ and τ1 follow v_pub, which follows E_h, so the batched rows (100') and (101') carry constants fixed before the batching challenge.
- Groups and claims get independent offsets through (g, c, i, t, u). The D path and u_H are shared once per fold.
- Chunk-keyed offsets would give one coordinate two offsets across aggregations, which is A3 again. Canonical indexing prevents it (3.12).

**A5. Offloaded setup path. Proof failure without R1.**
- Offsetting a setup group's t̂ or F digits per occurrence makes the occurrence image differ from the canonical reference (162).
- Lemma 9.1's comparison then fails, and honest proofs fail too.
- Repair: no t or F offsets on setup groups (R1). Their partial openings stay offset (3.10).

**A6. Free nonce rule and backtracking. Soundness unaffected.**
- The verifier checks only nonce width and proof of work. Every probe is a counted query (line 1886).
- Backtracking can, however, push the honest query count past Q_max, which breaks the S2 admissibility of Definition 9.2.
- Repair, for completeness only: cap the honest nonce probes globally and count the cap in Q_max. [not proved]

**A7. Namespace collision. Break without R2.**
- If an offset tag collides with a challenge stream, fixing H_off fixes some challenges. Theorem 3.1's "for every fixed H_off" then conditions ε_int on known challenges.
- Repair: a separate oracle with a distinct domain string (Section 1.1).

**A8. Lift versus quotient-free target forms. Implementation hazard.**
- On the lift route the offset enters unreduced, as c_i(α)·u_i(α). On the quotient-free route it enters reduced, through κ.
- Swapping them changes the honest quotient on the lift route, so honest proofs fail.
- Soundness holds for whichever fixed form the verifier uses. However, the extracted relation is then not the intended one, and the next level's composition is unverified.
- Repair: test both routes against the toy identities in `algebra_check.py`.

**A9. Family substitution. Break without R4.**
- A schedule with a different offset profile under the same digest makes the extractor apply the wrong relation.
- Repair: bind the profile in the digest (R4).

## 5. Gaps

- **G1. Realization of H_off.** The aux-oracle model is argued, not proved.
  - A clone-squeeze realization (`sponge_fingerprint`) makes the offsets H_FS outputs at offset-tagged keys. It needs a proof that this sub-oracle may be held fixed in Proposition 10.44 and Theorem 10.46.
  - The recommended realization in Section 1.1 avoids this, at the cost of a side digest of the absorbed messages.
- **G2. Call sites of Corollary 10.25.** The four call sites in 3.4 come from reading Sections 9 to 11, not from a mechanical check.
- **G3. Code-level layout.** Not checked against `/tmp/akita-w2/akita`:
  - the tensor-k4 projected digit layouts;
  - the exact residual form of (120) in code;
  - the stage order, namely that fold h-1's nonce precedes the C_{W,h} absorb.
- **G4. Chunked openings (Section 11).** Argued (3.12). The aggregate rows (227) to (231) were not re-derived term by term.
- **G5. Schedule families (Section 10.4).** Argued (R4).
- **G6. Terminal and tensor reduction.** Proposition 10.29 and Lemma 10.28 are argued, not redone.
- **G7. Verifier time.** The op counts are exact under the model in `cost.py`. The +5% to +20% figure is an estimate, not a measurement.
- **G8. Completeness-side items** (outside this half, recorded here):
  - selection by the free nonce rule (F1);
  - S2 under backtracking (A6);
  - the un-offset regions (F2), including the L0 and L1 quotient digits that variant Q omits.
- **G9. Quoted lemmas.** The paper's Section 10 lemmas are assumed correct. Only the edited steps are re-proved.
- **G10. Offloaded schedule.** For `fp32_dense_recursive` the spec is argued from its L0 to L1 edge, and its costs are not computed.
- **G11. Adaptive requests** (F3). Argued.
