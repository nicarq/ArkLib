# Edited Akita (F′, P_256, C1): one specification, as a diff against the paper

Worker s20-normative-spec. Base commit efbd142fd. Akita revision 999b59f0b4ba5caa8790d48cb2fd8d14a5e99719. Paper: `refs/akita.txt` (ePrint 2026/1983); "line N" is a line of that file. Code paths are under `crates/` at 999b59f0 (`git show HEAD:<path>` in `/tmp/akita-w2/akita`).

Sources merged here: `offset/soundness-final.md` (SF) Sections 0 to 2 and 6.1, `offset/completeness-final.md` (CF) Sections 1.1, 2 and 3, and the two toy scripts. Part A is the specification. Part B is the consistency audit. Part C is the summary for the author.

Labels: [read] text or code I opened, [run] a program I ran or a stored log I read, [exact] arithmetic I recomputed, [cited] taken from SF or CF and not reopened, [argued], [guess].

No offset, no side digest and no restart loop exists in the code at 999b59f0. Every code location below is where the unedited code would change.

**Revision of 25 December 2026** (not by worker s20; `fixes-final/CHANGES-2.md` lists every change). The sentence "Nothing here is implemented", which stood here, is no longer true. Three things changed after this document was written:
1. **The edit without the exact filter runs in code** as one patch on 999b59f0, at 30 variables on C1 [run: s22]. Sizes and verify time are in Part C.
2. **A third component was added: the exact challenge filter** at L4, L5 and T (new section A15, requirement R12). It is not implemented.
3. **B9 is closed**, with two further choices that this audit did not list (the own-group rule and the challenge and basis of row (102′)). The formulas are in A2 and B9. They are the ones of `swarm/s22-inner-offsets/o10-formulas.txt`.

Parts A and B are otherwise as s20 wrote them. This document writes T_DIG for the tag that SF and CF now call T_SIDE; the bytes are the same.

## Possible errors found (details in Part B)

1. **Equation label.** SF and CF both call the row `K_2 ξ_2 = p` "(48)". In the paper, (48) is `Mx̂ = p`, the depth-0 row (line 2236). `K_L ξ̂_L = p` is the third relation of (47) (line 2232). The mathematics is unaffected. [read] (B1)
2. **Second code site for the R7 bound.** SF E5 and CF name one site for the per-claim bound, `stages/physical_l2_norm.rs:182-197`. The same `(b/2)²` bound is also in `akita-params/src/sis/physical_l2.rs` (block selection at 220-241, `validate_integer_soundness` at 250-316), which the verifier calls first. If only the named site changes, the code enforces (87) with 32·32 and not (87′) with 63·63. At C1 both pass, so no proof step fails. [read] [exact] (B2)
3. **R8 wording.** SF R8 says "admit on y". CF Definition A tests the range on y and the ℓ2 cap on z. A prover that tests the cap on y is rejected whenever ‖y‖² ≤ S_max < ‖z‖². [read] (B3)
4. **Attempt counts.** SF binds "4,096 attempts per fold" into the digest. CF's P_256 gives fold 0 one attempt per root phase, with nonce n < 256. The verifier's nonce set at L0 is not stated by either document. [read] (B4)
5. **Normative text is split.** CF says "The normative text is soundness-final.md Sections 1 and 2", and then adds four requirements that SF does not contain (terminal encoding admission, restart from a saved state, the preview's digest copy and its install at commit, the empty absorb). [read] (B5)

---

# Part A. Specification

## A0. Scope and fixed data

- Schedule: fp32_dense, direct, 30 variables, q = 2^32 − 99, E = F_{q^4}. One polynomial, one group, no chunking, no offloaded edge. [cited: SF 0]
- Levels: L0, L1 use coefficient packing and the quotient-lift route (d_A = 2048). L2 to L5 use evaluation trace and the quotient-free route (d = 128). T is the terminal. Paper (127), line 3714. [read]
- Level h consumes commitment C_{W,h} (witness w^(h)) and produces w^(h+1) and C_{W,h+1}. Fold 5 produces the terminal inner state instead.

| Level | Response base × depth | Admitted interval of the tested value | Route | Cap S_max (C1) |
|---|---|---|---|---|
| L0 | 2^3 × 6 | [−149796, 112347] | ℓ∞ | |
| L1 | 2^4 × 3 | [−2184, 1911] | ℓ∞ | |
| L2 | 2^4 × 3 | [−2184, 1911] | ℓ∞ | |
| L3 | 2^5 × 2 | [−528, 495] | ℓ∞ | |
| L4 | 2^6 × 2 | [−2080, 2015] | ℓ2, LimbGram | 776,026,197 |
| L5 | 2^6 × 2 | [−2080, 2015] | ℓ2, LimbGram | 1,603,011,704 |
| T | clear, 16,384 coordinates | i16, Rice payload ≤ 24,576 bytes | ℓ2 | 1,135,350,370 |

[cited: CF 2.5]

Order of one level (paper Figure 4, lines 2776 to 2830; SF E1) [read]:

… ṽ (L2 to L5) → **[E_h]** → v_pub^(h) → ϑ → attempt nonce → proof-of-work counter → **[F_h]** → c_h (squeezed, nothing absorbed in between) → C_{W,h+1} → α, τ0, τ1 → Stage 1 → Stage 2 → …

At C1 every fold and the terminal has a proof-of-work entry after the attempt nonce (`FoldChallengeWork`, 10, 6, 4, 3, 3, 3, 3 bits at levels 0 to 6). [run: `referee-fixes/k5_plan_dump.log`]

## A1. Side digest d (new object)

**Paper.** No such object. The paper has one transcript oracle H_FS (line 1885: "queries to the Fiat–Shamir oracle HFS, counting every nonce probe").

**New text.**
- The transcript keeps a 32-byte value d beside its sponge.
- Creation: d := SHA3-256(T_DIG).
- Each absorb of a byte string m: d := SHA3-256(T_DIG ‖ d ‖ LE64(|m|) ‖ m). m is the word-aligned bytes exactly as given to the sponge.
- Nothing else changes d: no squeeze, no challenge value, no proof-of-work candidate that is not the accepted one, not the 8 proof-of-work check bytes.
- T_DIG := the name `akita-pcs/offset-digest/v9`, zero-padded to 32 bytes.
- d is never sent and never absorbed into the sponge.

**Who.** Prover and verifier each keep d. The verifier reads no digest from the proof.

**Code.** `akita-transcript/src/proof_stream.rs` and `proof_stream/channel.rs` (every absorb goes through `prover_message_with`, `public_message_as` and the verifier's counterparts; public absorb at `channel.rs:80-84`, prover messages at `proof_stream.rs:470-475` and `609-613`). Creation absorbs come from spongefish 0.8.0 `narg_prover.rs:140-151` and `duplex_sponge.rs:333-338`. [read]

## A2. Offset oracle and addressing (new object)

**Paper.** None.

**New text.**
- A site s is one (key, level, object, group). Its tag is ℓ_s := LE32(level) ‖ LE32(object) ‖ LE32(group) ‖ 0^4 (16 bytes). Objects: resp 1, t 2, F1 3, F2 4, e 5, H1 6, H2 7.
- d_s is d at the site's key (A4).
- Stream of chunk j: X_{s,j} := SHAKE256(T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j)). The input is 84 bytes.
- Coordinate i of a site lies in chunk j = ⌊i/4096⌋.
- T_OFF := the name `akita-pcs/offset-xof/v9`, zero-padded to 32 bytes.
- The level in the tag of a T_{h+1} object is h+1, although its key is F_h. [read: SF 8 W1, CF Lemma 5.3′(iii), `final_checks.py` line 185]
- Coordinate order inside a site (SF R3): u_e by (g, c, i, t, u) of (100); u_t by the A-image order; u_F and u_H by slice and row; o^(h) by response coefficient u ∈ [N_A].
- **Linear order (closed on 25 December 2026; SF 2.1; [run: s22]).** Every index is row-major and starts at 0. A coordinate is one Z_q coefficient in the power basis of its ring. The offset is added to the coefficient before decomposition. The group is in the tag, never in the index. With C claims, B live blocks, n_A rows of A, d_A the inner ring dimension, k = 4, s = 128, d = 128:
  - u_t (L1 to L5): len = C·B·n_A·d_A, idx(c, i, r, J) = ((c·B + i)·n_A + r)·d_A + J.
  - u_e at trace levels (L2 to L5): len = C·B·d_A, idx(c, i, J) = (c·B + i)·d_A + J.
  - u_e at packing levels (L0, L1): len = C·B·k·s, idx(c, i, t, u) = ((c·B + i)·k + t)·s + u, with t the plane of the element β_t of the canonical F_q-basis of F_{q^4} and u the coefficient in the challenge subring R_s.
  - u_F1, u_F2, u_H1, u_H2: len = R·d, idx(ρ, j) = ρ·d + j, with ρ over the ring elements of the digitized image in relation-row order (the B rows, slice-major then row; the rows of the first F map; the D rows; the rows of the first H map). The terminal images carry no offset.
  - Both rows that read u_e use the one index above.
- **Groups (closed on 25 December 2026; own-group rule).** u_t, u_F1 and u_F2 exist only for the level's own group, the one committed at fold h − 1, with tag its index at level h. u_e has one site per group. u_H1 and u_H2 have one site per level, tag 0. At C1 every tag is 0.

**Who.** Prover and verifier each compute every stream. The proof carries no offset.

**Code.** New module. No existing code.

## A3. Samplers (new)

**Z_q sampler (inner offsets).** Within one chunk, elements consume the 32-bit little-endian words of X_{s,j} in order. An element is the first word below q. If 8 consecutive words are all ≥ q, it is the eighth word mod q. An element uses 1 to 8 words. The next element starts at the next unused word.

**Window sampler (response offsets).** Coordinate i takes byte i mod 4096 of its chunk.

| Level | Window | Offset from byte b |
|---|---|---|
| L2 | [−136, 119] | b − 136 |
| L3 | [−16, 15] | (b mod 32) − 16 |
| L4, L5 | [−32, 31] | (b mod 64) − 32 |

Each window value is hit by the same number of byte values. [run: `final_checks.log` part 1]

## A4. Keys and sites

- **E_h** := d after the last absorb before v_pub^(h). At L0 that absorb is the last preamble or application message. At L1 it is L0's handoff v_W. At L2 to L5 it is ṽ.
- **F_h** := d after fold h's accepted proof-of-work counter is absorbed. c_h is squeezed next.
- **T_{h+1} := F_h.** The inner offsets of C_{W,h+1} are keyed there, before C_{W,h+1} is absorbed.

| Level h | Objects keyed at T_h = F_{h−1} (level tag h) | Objects keyed at E_h | o^(h), keyed at F_h |
|---|---|---|---|
| L0 | none | u_e 262,144; u_H1 256; u_H2 128 | none |
| L1 | u_t 225,280; u_F1 1,024; u_F2 128 | u_e 56,320; u_H1 256; u_H2 128 | none |
| L2 | u_t 38,400; u_F1 256; u_F2 128 | u_e 3,840; u_H1 256; u_H2 128 | 131,072 |
| L3 | u_t 12,288; u_F1 256; u_F2 128 | u_e 1,536; u_H1 256; u_H2 128 | 65,536 |
| L4 | u_t 7,168 | u_e 1,024 | 32,768 |
| L5 | u_t 7,168 | u_e 896 | 16,384 |
| T | none | none | none |

Totals: 619,520 inner offsets and 245,760 response offsets per verification. [exact: recomputed from the table]

No offset on: the root application commitment, registered setup commitments, the terminal (SF R1).

## A5. Where the prover adds offsets

**Paper, line 1397:** "For full-field decompositions we take k = δ and lift a canonical residue x ∈ [0, q) to the integer x̃ := x if x ≤ T, x − q if x > T, T := min(T_k, ⌊q/2⌋)."

**New text (inner offsets, a Z_q value, all digit planes).** The prover decomposes x + u mod q in place of x, by the same lift rule:

| Object | Paper | New |
|---|---|---|
| commitment image digits | t̂ = G^{-1}_{b_open}(A s) | t̂ = G^{-1}_{b_open}(A s + u_t) |
| first F chain digits | û_1 = G^{-1}_{−2}(B x) | û_1 = G^{-1}_{−2}(B x + u_F1), per slice x of t̂ |
| second F chain digits | ξ_2 = G^{-1}_{−2}(F_1 û_1) | ξ_2 = G^{-1}_{−2}(F_1 û_1 + u_F2); p = F_2 ξ_2 |
| partial opening digits | ê = G^{-1}_{b_open}(e) | ê = G^{-1}_{b_open}(e + u_e) |
| first H chain digits | v̂_1 = G^{-1}_{−2}(D ê) | v̂_1 = G^{-1}_{−2}(D ê + u_H1) |
| second H chain digits | ξ_2 = G^{-1}_{−2}(H_1 v̂_1) | ξ_2 = G^{-1}_{−2}(H_1 v̂_1 + u_H2) |

**Paper, Figure 4, line 2809:** "P keeps n only if every sampler succeeds and every z_g = Σ c^A_{g,c,i} s_{g,c,i} (73) meets its certificate."

**New text (response offsets, an integer, L2 to L5 only).** The prover computes z as before, sets y := z + o^(h) over Z, and commits the δ_f balanced digits ŷ of y where the paper commits the digits ẑ of z. The offset is an integer added before decomposition. It is not a digit. At L2 its window spans two digits.

**Not changed.** The digits ẑ of z at L0 and L1. The root t̂. The quotient digits at L0 and L1. The terminal response z_T, sent in the clear. So w^(1) and w^(2) still hold un-offset response digits; from w^(3) on every non-padding digit is the digit of an offset value. [cited: CF L13]

**Who.** Prover only.

**Code.** t̂: `akita-cpu-backend/src/opaque/recursive/commit.rs:115-154` [cited]. ê: `akita-types/src/proof/witness_emission.rs:37` [read: function location]. Lift threshold: `akita-algebra/src/ring/cyclotomic/decomposition.rs:16-32` [read: function location]. Response digits: `akita-cpu-backend/src/opaque/fold.rs:196` and `opaque/witness_build/finalize.rs:769-790` [read]. The digit loop at `finalize.rs:769-790` drops the final carry without a test.

## A6. Where the verifier subtracts inner offsets (rows of Figure 5)

**Paper, Figure 5, lines 3305 to 3352.** Quoted rows:
- (102): "Σ c_{g,c,i}(Y) e_{g,c,i}(Y) = L_g(G_{b_g,M_g} z_g)(Y)"
- (103): "Σ c_{g,c,i}(X) e_{g,c,i}(X) = a_g^⊤ G_{b_g,M_g} z_g(X)"
- (104): "Σ c^A_{g,c,i} t_{g,c,i} = A_g z_g"
- (105): "B_g x_{B,g,s} = u_{g,s}"; "The complete image … is either the raw payload or the recomposition of û_{g,1}."
- (106): "D concat(ê_0, …, ê_{G−1}) = v"; "The image is the raw payload or the recomposition of v̂_1."
- (47), line 2232: "Mx̂ = G_{A_1,·} ξ̂_1, K_j ξ̂_j = G_{A_{j+1},·} ξ̂_{j+1} (1 ≤ j < L), K_L ξ̂_L = p."
- (100), line 3244: "… Σ_ℓ b^ℓ_{1,g} ê_{g,c,i,ℓ,t,u} = v_root"
- (101), line 3252: "Σ ϑ_{g,c} θ_g ω^⊤_{Tr,g} ê_{g,c} = v̄_root"

**New rows.** Here t_i and e_i are no longer recomposed as G t̂_i and G ê_i. They are G t̂_i − u^t_i and G ê_i − u^e_i.

```
(104′)  Σ_i c^A_i (G t̂_i − u^t_i) = A (G ẑ)                    L1. L0 keeps (104).
(104″)  Σ_i c^A_i (G t̂_i − u^t_i) = A (G_{b_z} ŷ − o^(h))       L2 to L5
(102′)  Σ_i c_i (Ĝ ê_i − Pack(u^e_i)) = L(G ẑ)                 L0, L1
(103″)  Σ_i c_i (G ê_i − u^e_i) = aᵀ (G_{b_z} ŷ − o^(h))        L2 to L5
(105′)  B x_σ − G_{−2} û_{1,σ} = −u_{F1,σ}                      L1 to L3 (compressed C_{W,h}). L0, L4, L5 keep (105).
(106′)  D ê − G_{−2} v̂_1 = −u_H1                               L0 to L3 (compressed v_pub). L4, L5 keep (106).
(47′)   K_1 ξ_1 − G_{−2} ξ_2 = −u^(2),  (K_1, u^(2)) ∈ {(F_1, u_F2), (H_1, u_H2)}    L0 (H), L1 to L3 (F and H)
(47), last relation   K_2 ξ_2 = p, unchanged
(100′)  right side becomes v_root + Σ_{g,c,i,t,u} ω^(100)_{g,c,i,t,u} u^e_{g,c,i,t,u}       L0, L1
(101′)  right side becomes v̄_root + Σ_{g,c} ϑ_{g,c} θ_g ω_{Tr,g}(u^e_{g,c})                L2 to L5
```

**At α, lift route (L0, L1). Paper (113) to (115), lines 3416 to 3430**, for example (114): "[A(α)z(α)]_r − Σ c_i(α^{k h_car})[t_i]_r(α) − (α^{d_A} + 1)Q_{A,r}(α) = 0". New: replace [t_i](α) by [G t̂_i](α) − u^t_i(α), [e_i](α) by [G ê_i](α) − u^e_i(α), and each compression image likewise. The offset products are unreduced, c_i(α)·u_i(α). The quotients are the paper's.

**At α, quotient-free route (L2 to L5). Paper (120), line 3526:** "z_r(α) := Σ_{c∈Occ_r} Σ_j κ_{A_{r,c},α}(j) w_{addr_{r,c}}(j) − Y_r(α)". New: the public term Y_r(α) changes by the reduced offset terms, with κ of (117):
- rows (104″) and (103″): Y_r(α) gains + Σ_i Σ_j u_{i,j} κ_{c_i,α}(j);
- rows (105′), (106′), (47′): Y_r(α) gains − Σ_j u_j α^j (that is, κ_{1,α}(j) = α^j, and the sign of the displayed rows).

The unreduced form A(α)·o(α) is wrong on this route. A verifier that uses it rejects honest proofs. [run: `accept_toy.log`, 20 of 20]

**Who.** The verifier computes every u from its own d and every target term. The prover computes the same values to run the sum-checks.

**Code.** Verifier relation claim and weights: `akita-types/src/proof/relation.rs:401-660` (`relation_claim_from_*`), `akita-verifier/src/stages/ring_switch.rs`, `akita-verifier/src/stages/relation_claim.rs`, `akita-types/src/proof/compression_relation_weights.rs` [read: file and function names only; lines not audited]. Scalar row: `akita-verifier/src/stages/opening_semantics.rs` [guess at the file].

## A7. Where the verifier subtracts the response offset in the relation (Stage 2)

**Paper (125), lines 3594 to 3602:** "V_{α,τ1} + γ s_claim = Σ_{x∈{0,1}^{μ′}} [ w̃(x) m_{τ1}(x) + (γ eq̃(r_virt, x) + ζ_bin eq̃_{I_bin}(r_virt, x)) · w̃(x)(w̃(x) + 1) ]".

**New text (L2 to L5).** Let ū be the table on the witness cube with ū(π(u, 0)) := o_u for u ∈ [N_A] and 0 elsewhere. Only the relation term is shifted:

```
(125′)  V′ + γ s_claim = Σ_x [ (w̃(x) − ũ(x)) m_τ1(x) + (γ eq̃(r_virt, x) + ζ_bin eq̃_Ibin(r_virt, x)) w̃(x)(w̃(x) + 1) ]
```

- V′ is the paper's V_{α,τ1} with the inner-offset terms of A6. It contains no response-offset term.
- Last round at r_2: (v_W − ũ(r_2))·m_τ1(r_2) + (γ eq̃(r_virt, r_2) + ζ_bin eq̃_Ibin(r_virt, r_2))·v_W(v_W + 1), plus v_W·m_bind(r_2) at L4 and L5.
- The response enters only rows (103″) and (104″), on plane 0 with weight b^0 = 1. So Σ_x m_τ1(x) ū(x) equals minus the reduced offset target of those two rows.
- L0 and L1 keep (125) with V′.

**Who.** The verifier computes ũ(r_2) in N_A multiply-accumulates. The prover sends the true v_W = w̃^(h+1)(r_2), as in the paper.

**Code.** `akita-verifier/src/stages/stage2.rs:300-342` and `480-492` [read]. There m_τ1(r_2) is not one variable. It is the sum of `relation_weight + coefficient_packing_weight`, the compression oracle's relation weight and the trace oracle's weight. ũ(r_2) multiplies that whole sum and not the `physical_l2_oracle` weight (m_bind). γ is `batching_coeff` and multiplies only eq̃·w(w+1). [read] [exact: the last-round value of a product of multilinear extensions]

## A8. Norm check (L4 and L5)

**Paper.**
- (81), line 3018: "z_u^Z := Σ_{a=0}^{δ_f−1} b^a w^(h+1)(π(u, a))"
- (83), line 3029: "E_int(ẑ) = E_resp and E_resp ≤ S_max"
- (84), line 3046: "U_dir := N_A (Σ_a b^a B_dig,a)²"; "The direct route is admissible only when max{U_dir, S_max} < q."
- (86), line 3074: "p_{t,a,a′} := Σ_{u∈I_t} z_a(u) z_{a′}(u)", with "z_a(x) := w^(h+1)(π(x, a))"
- (87), line 3081: "|I_t| B_dig,a B_dig,a′ < q/2"
- (88), line 3087: "E_resp = Σ_t ( Σ_a b^{2a} p̄_{t,a,a} + 2 Σ_{a<a′} b^{a+a′} p̄_{t,a,a′} )"
- (90), line 3131: "Σ_x (P_rng(x) + ζ_norm P_norm(x)) = C_rng + ζ_norm C_norm"
- (92), line 3156: "Σ_a η_norm^{a+1} z̃_a(r_virt) = Σ_{u∈[N_A]} Σ_a η_norm^{a+1} eq̃(r_virt, u) w^(h+1)(π(u, a))"
- (93), line 3165: "Σ_x (P_base(x) + P_bind(x)) = C_base + C_bind"

**New text.** b = 64, δ_f = 2. The committed planes hold the digits of y, unshifted. The offset is subtracted on plane 0 only, in three places: the integer coordinate, the claim tables, the leaf.

```
(81′)  z_u^Z := Σ_a b^a w^(h+1)(π(u, a)) − o_u
(82′)  E′_int(ŷ) := Σ_u (z_u^Z)²
(83′)  E′_int(ŷ) = E_resp ≤ S_max        (C1 caps; the paper's canonical fixed-width encoding)
(84′)  U′_dir := N_A (B′_0 + Σ_{a≥1} b^a B_dig,a)² = N_A · 2,111²;  direct route only if max{U′_dir, S_max} < q
(86′)  z′_0(x) := w(π(x, 0)) − o_x,  z′_a := z_a for a ≥ 1;  p′_{t,a,a′} := Σ_{u∈I_t} z′_a(u) z′_{a′}(u)
(87′)  |I_t| B′_a B′_{a′} < q/2,  B′_0 := 63,  B′_1 := 32
(R7)   reject unless |p̄′_{t,a,a′}| ≤ |I_t| · B′_a · B′_{a′}
(88′)  (88) with p̄′
(90′)  (90) with P′_norm built from z′ and C′_norm from p′
       P → V: s_claim and v_a := z̃_a(r_virt) for a < δ_f        (unshifted planes)
       V uses z̃′_0(r_virt) := v_0 − õ(r_virt),  z̃′_a(r_virt) := v_a for a ≥ 1,
       õ(r_virt) := Σ_{u∈[N_A]} eq̃(r_virt, u) o_u
(92)   unchanged
(93′)  (93) with P′_base from (125′);  P_bind and C_bind unchanged
```

- At C1 both levels fail (84′) (U′_dir = 146,024,726,528 and 73,012,363,264, both ≥ q), so both use the digit-expanded route. block_len stays 4,096. N_pair stays 24 (L4) and 12 (L5). 4,096·63² = 16,257,024 < q/2 = 2,147,483,598. [run: `final_checks.log` part 3]
- The other three combinations of "binding shifted or not" and "leaf subtracts or not" are excluded. Two of them reject honest proofs of a convention-N prover. [run: both logs]

**Who.** Prover: computes p′ on z′ (plane 0 minus o), sends E_resp = ‖z‖², the claims p′, and the unshifted v_a. Verifier: checks E_resp ∈ [0, S_max], (R7), (88′), computes õ(r_virt) in N_A multiply-accumulates, subtracts it from v_0 at the leaf, forms C_bind from the unshifted v_a.

**Code.**
- Per-claim bound: `akita-verifier/src/stages/physical_l2_norm.rs:182-197` (`digit_abs = fold_basis/2`, `claim_abs_bound`). [read]
- Leaf: `akita-verifier/src/stages/physical_l2_norm.rs:50-108` (`expected_output_claim`, the `virtual_evaluations` products). Subtract õ(r_virt) from limb 0 there. [read]
- Binding claim: `akita-verifier/src/stages/stage1.rs:258-266` (`batch_l2_virtual_evaluations`). Unchanged. [read]
- Shape and (87′), (84′): `akita-params/src/sis/physical_l2.rs:220-241` (block selection) and `250-316` (`validate_integer_soundness`), called from `physical_l2_norm.rs:166-167`. Not named by SF or CF (B2). [read]
- Prover side: `akita-cpu-backend/src/opaque/sumcheck/physical_l2_norm.rs` (claims at about 254, 343, 375). [read: grep only]

## A9. Admission (prover)

**Paper, Definition 10.5, line 4433:** "HAdm_{h,r}(z) := Enc_{h,r}(z) ∧ (true if p_{h,r} = ∞; ‖z‖²_{2,coef} ≤ S_max,h,r if p_{h,r} = 2)", with (147), line 4421, and "Enc_{h,r}(z) holds exactly when every coefficient lies in [−M_{h,r}, T_{h,r}]".

**New text.** A fold attempt at L0 to L5 is admitted when:
- (A1) its proof-of-work search finds a counter;
- (A2) every fold-challenge sampler succeeds;
- (A3) every coordinate of the tested value lies in [−M, T] of (147). The tested value is z at L0 and L1 and **y = z + o^(h) at L2 to L5**;
- (A4) at L4 and L5, **‖z‖² ≤ S_max** (z, not y).

The decomposition of y must not drop a final carry. (A3) implies it.

A terminal attempt is admitted when (A1), (A2), every coordinate of z_T fits the scheduled encoding (i16, payload ≤ 24,576 bytes), and ‖z_T‖² ≤ cap_T. This is the paper's rule (line 3761: "the resulting clear response z satisfies its scheduled encoding and norm checks").

**Who.** Prover only. The verifier tests nothing about y beyond the range check (80).

**Code.** `akita-prover/src/protocol/fold_grind.rs:100-135` (terminal probe) and `220-262` (fold probe) [read]; `ValidatedFoldProbePlan` / backend probe kernels [cited].

## A10. Previews and commit (prover)

**Paper, line 2807:** "P → V: a nonce n from a set of size N_try,h." The paper does not describe previews.

**New text.**
- Each attempt runs on a preview that starts from a copy of the live sponge **and of the live d**.
- The preview absorbs the attempt nonce, then the accepted proof-of-work counter, into both.
- o^(h) and c_h for admission are derived on the preview at F_h.
- A rejected attempt leaves the live sponge and the live d unchanged.
- For the kept attempt, commit installs the preview's sponge **and the preview's d** on the live channel. The empty absorb that commit makes on the live sponge must not remain in the live d.
- C_{W,h+1} and its T_{h+1} offsets are computed after commit, for the kept attempt only.

**Who.** Prover only. The verifier absorbs the nonce and the counter it reads, once each.

**Code.** `akita-transcript/src/proof_stream.rs`: `FoldWork` struct 902-907 (add the digest), `FoldWork::commit` 935-951 (empty absorb at 945-949), `FoldPreview::new` 960-975 (sponge copy at 967, nonce absorb at 969), `FoldPreview::grind` 985-1001. Call site `akita-types/src/transcript_grinding/replay.rs:378-399`. [read]

## A11. Restart policy P_256 (prover)

**Paper, line 1887:** "Every response-producing stage, including the terminal, records a nonce set of cardinality N_try,h and a deterministic joint retry rule." **Line 4402:** "an abort has one of three causes: (1) at some response-producing stage, every allowed nonce attempt fails … (2) a required final factor of an evaluation-trace tensor reduction vanishes; or (3) a proof-of-work search exhausts its nonce allowance."

**New text.**

```
compute everything before fold 0's first attempt once; save state Σ_0 = (sponge, d, argument string, plan cursor)
for n in 0 .. 255:                                   (root phase n)
    restore Σ_0
    run the fold-0 attempt with nonce n; if not admitted, next n
    for stage in L1, L2, L3, L4, L5, T:
        try nonces 0 .. 4095 on previews; keep the first admitted
        if none is admitted, next n
        commit the kept attempt
    if a tensor factor is zero or a field challenge pool runs out, next n
    output the live argument string
abort
any proof-of-work search failure: abort
any field pool failure before the loop: abort
```

The output holds the pre-loop messages and, per stage, only the kept attempt's messages.

**Who.** Prover only. No verifier check reads the policy. The policy changes the honest query count (A14).

**Code.** `akita-prover/src/protocol/fold_grind.rs:191-204` (`first_jointly_accepted_nonce`, which returns an error on exhaustion), `akita-params/src/transcript_grinding.rs:19-21` (`FOLD_RESPONSE_NONCE_BITS = 12`, `FOLD_RESPONSE_ATTEMPTS = 4096`), the prove driver `akita-prover/src/protocol/prove/execution.rs` (root loop and Σ_0), `akita-types/src/transcript_grinding/replay.rs` (plan cursor). [read]

## A12. C1 cap

**Paper.** S_max is "fixed by the schedule" (line 3030). The published fp32 schedule has L5 cap 1,457,283,367.

**New text.** L5 cap := ⌈1.1 × 1,457,283,367⌉ = 1,603,011,704. L4 and T caps unchanged. [exact]

- The L5 Module-SIS radius 64·13²·1,603,011,704 = 2^43.979 stays inside its key 2^44. The cap could rise to 1,626,496,490 before the key changes. [exact]
- The E_resp width stays 31 bits. [exact]

**Who.** Schedule. Prover tests it (A4). Verifier checks E_resp ≤ S_max.

**Code.** The committed artifact `artifacts/schedules/fp32_dense.aks` and the planner (`akita-planner/src/schedule_params/candidate/recursive.rs`). The bare revision has no cap multiplier. The C1 plan was produced with the archived probe patch (`pricing/planner-probe.patch`, `W2_CAPMUL_<level>`). [cited: CF 1.3]

## A13. Version bump and digest binding

**Paper, line 1889:** "The schedule digest binds these values and all opening shapes and level descriptions, and is absorbed before the first challenge (Figure 7)."

**New text.**
- PROTOCOL_VERSION 8 → 9. Every `akita-pcs/…/v8` tag becomes `…/v9`.
- The schedule digest additionally binds: the offset profile (sites, lengths, tags, windows, samplers), the C1 caps, the policy P_256 (N = 256 root phases, 4,096 attempts), and (λ_FS, Q_max) = (50, 2^64).
- Added on 25 December 2026: it also binds the challenge-filter definition of A15 (SF R10). SF now treats N = 256 as prover policy that nothing binds today (SF 2.1).

**Who.** Both sides compute the digest. It is absorbed first.

**Code.** `akita-transcript/src/proof_stream.rs:55` (`PROTOCOL_VERSION`), `68-69`, `74`, `77`, `83` (tags), `proof_stream/digest.rs:17` (field digest tag), `proof_stream/tests.rs:114-121` (asserts version 8). Descriptor binding: `bind_instance` at `proof_stream.rs:263`, called from `akita-prover/src/protocol/prove/execution.rs:368` and `akita-verifier/src/fold/verify.rs:202`. Grinding policy bytes, which already bind the attempt count: `akita-params/src/transcript_grinding.rs:42-55`. [read] The byte encoding of the new fields is not specified (B13).

## A14. Declared soundness profile

**Paper, line 1885:** "Every schedule records a target λFS and a maximum number Qmax of classical queries to the Fiat–Shamir oracle HFS, counting every nonce probe; the security claim covers only adversaries within this count."

**New text.** The edited schedule records (λ_FS, Q_max) = (50, 2^64).
- (Q_max + 1)·ε_int ≤ 2^−50.31, with ε_int ∈ [2^−114.548, 2^−114.307], the same bracket as the published schedule. [run: `final_checks.log` part 4] (Revision of 25 December: these are the figures of the script as s20 read it. SF now gives ε_int term by term, 2^−114.48, and a generous bracket [2^−114.538, 2^−114.297]. With the exact filter of A15 three fold terms can only fall, inside the same bracket: SF P17.)
- The honest prover's worst-case query count under P_256 is 2^41.614 (with the cited plan count) or 2^42.022 (code-only count). For the published sequential prover it is 2^33.833 or 2^34.190. So Q_max = 2^42 is not admissible. [cited: SF 7.1; run]
- Neither the paper nor the code at 999b59f0 records a pair for fp32. [cited: SF 7.5]

**Code.** No field exists. See A13.

## A15. Exact challenge filter (added on 25 December 2026; SF E7, R12)

**Paper, lines 9454 to 9459:** the filter at the families with an operator-norm threshold is a fixed-point predicate ("the fixed-point predicate accepts exactly when U_k ≤ T²∆²"), with ε = 4 and r = 124 at d = 128 (lines 9562 to 9567). The code uses `eps_root` = 1, so r = 31 (`akita-challenges/src/op_norm.rs:218`), and rejects a candidate it cannot decide (`accept_strict_parts`, line 232). The header of that file states "accept(c) iff gamma_D(c) <= T" (`op_norm.rs:1, 10`). [read: s23]

**New text.**
- At L4, L5 and T a candidate c of the weight-31 ternary shell in Z[X]/(X^128 + 1) is accepted if and only if ρ(c) = max_ω |c(ω)| ≤ 13, with ω over the roots of X^128 + 1. No shell element has ρ(c) = 13, so this equals ρ(c) < 13. The pool layout, the candidate order and the run-out rule are unchanged. L0 to L3 are unchanged.
- **R12.** The verifier and the prover MUST decide ρ(c) ≤ 13 exactly. An implementation MAY use the fixed-point test first and MUST decide the undecided band with an evaluation of at least 640 fractional bits and certified table error; that evaluation cannot be undecided, since |169 − |c(ω)|²| ≥ 792^-63. An undecided result MUST abort and MUST NOT be read as reject.
- No tie: 169 − c(X)·c(X^-1) mod (X^128 + 1) has constant coefficient 169 − 31 = 138 ≠ 0, and X^128 + 1 is irreducible over Q, so |c(ω)|² ≠ 169 at every root. [argued: s23]
- The bound 792^-63 = 2^-606.7 is argued (norm of a nonzero algebraic integer of the real subfield, each of 64 factors at most 792) and checked on samples. It is not in Lean. [argued: s23]

**Who.** Prover and verifier, through the one function that derives fold challenges. The change moves every later candidate index of a pool after a band candidate, so it is a consensus change, bound by the digest (A13).

**Why.** The abort bound of CF Theorem 8.1 is proved in Lean for this filter. For the code's predicate the mask law needs a counting premise on the band (`AnnulusOne`) that is not proved (CF Section 7). Soundness is unaffected by the choice (SF P14, P17, P18).

**Code.** `akita-challenges/src/op_norm.rs` (`accept_strict_parts`). Not implemented. The band is reached about once in 10^11 candidates, so tests need the 47 vectors of `lean-plan/annulus/witness.json` [run: s23] and vectors with ρ just above 13, which do not exist yet.

---

# Part B. Consistency audit

Compared: SF, CF, `completeness-final/accept_toy.py` (toy A), `soundness-final/final_checks.py` (toy S). Both scripts were rerun; exit 0; output byte-identical to the stored logs. [run]

Each finding gives both quotes. Severity: **E** possible error or contradiction, **S** specified in one document only, **O** choice left open, **N** notation.

### Items that agree in all four sources [read]

- Digest step formula, 32-byte initial input, LE64 length framing.
- H_off input layout T_OFF ‖ d_s ‖ ℓ_s ‖ LE32(j), 16-byte site tag, object numbers 1 to 7.
- Z_q sampler: words in order, first below q, eighth word mod q on 8 failures, position advances by words used.
- Window sampler maps.
- F_h after the nonce and the accepted counter; response offsets and T_{h+1} at F_h; E_h before v_pub.
- Plane-0 subtraction, B′_0 = max |d − o|, the per-claim bound, unshifted (92), leaf subtraction (toy A, SF, CF).
- γ on eq̃·w(w+1) only, ζ_bin alone.
- Site lengths: the E1 table sums to 619,520 and 245,760; CF's D = 262,528 + 256·356,992 = 91,652,480. [exact]

### B1 (E). "(48)" is the wrong equation number

- SF E3: "(47') K_1 ξ_1 − G_{−2} ξ_2 = −u^(2) … (48) K_2 ξ_2 = p unchanged". SF P5: "By (48), K_2 ξ_2 = K_2 ξ'_2."
- CF Lemma 3.4 table: "(48) last chain row | where compressed | K_2 ξ_2 = p, unchanged".
- Paper line 2232: "… K_L ξ̂_L = p. (47)". Line 2234: "At depth L = 0, the entire chain is replaced by the direct row Mx̂ = p. (48)".
- Fix: write "the last relation of (47)". Toy S part 5 is titled "(47'), (48)" too.

### B2 (E). R7's bound has a second code site that neither document names

- SF E5: "The per-claim bound |p̄| ≤ block_len·(b/2)² (`stages/physical_l2_norm.rs:182-197`) becomes block_len·B'_a·B'_{a'}". CF 2.2: "(R7) reject unless … (E5, at stages/physical_l2_norm.rs:182-197)".
- Code `akita-params/src/sis/physical_l2.rs:220`: `let digit_abs = (fold_basis / 2) as u128;` then `max_block = (modulus/2 − 1) / digit_square` (227-235); and at 305-311 `claim_abs_bound = block_len · digit_abs²`, rejected if `>= modulus / 2`. The Direct branch (265-293) computes the unshifted U_dir.
- Effect: SF R7 says "(87') MUST hold" and "the direct route is allowed only if max{U_dir', S_max} < q". With one site changed, the code checks (87) and U_dir. At C1 the outcome is the same. [exact: 4,096·63² < q/2; U_dir ≥ q already]
- Fix: add the file to E5.

### B3 (E). Which value the ℓ2 cap is tested on

- SF R8: "The prover MUST admit on y, decompose y, and reject a dropped final carry." SF E2: "It admits the attempt on y".
- CF Definition A: "(A3) … The tested value is z_h at L0 and L1, and y_h = z_h + o^(h) at L2 to L5. (A4) At L4 and L5, ‖z_h‖² ≤ S_max,h."
- Toy A line 365: `ok = all(Y_LO <= x <= Y_HI for x in y) and norm <= cap` with `norm = sum(x * x for x in z)`.
- SF never states the cap test. Read literally, "admits on y" covers it.
- Fix: R8 should read "range on y, cap on z".

### B4 (E). Attempts per fold, and the L0 nonce set

- SF E5: "the retry policy P_256 with N = 256 root phases and 4,096 attempts per fold". SF R10: "N = 256 and 4,096 attempts".
- CF policy line: "N = 256 root phases. Each of L1 to T tries up to 4,096 nonces and keeps the first admitted." CF 2.4: "run the fold-0 attempt with nonce n". CF Theorem 3.10 table: "the nonce is below 256 at L0 and below 4,096 elsewhere; both fit 12 bits".
- The paper: "V rejects a nonce outside the set" (line 2811).
- Open: is the verifier's N_try,0 256 or 4,096? CF's acceptance proof uses the code's 12-bit width, so 4,096. SF's ε_int and its query counts are stated for the unchanged verifier, so 4,096 too. Neither says it. The digest field "4,096 attempts per fold" does not describe L0 under P_256.
- Fix: bind (N_try,h = 4,096 for every h, verifier side) and (N = 256, prover policy) as separate fields.

### B5 (S). Four prover requirements exist only in CF

- CF verdict: "Four points were implicit and are fixed here in writing": terminal encoding admission, restart from a saved state, "A preview carries the side digest … `FoldWork::commit` must install the preview's d together with its sponge. Its own empty absorb … must not be left in the live d", "Only the accepted counter enters d".
- SF E0 has the fourth ("not an unaccepted proof-of-work candidate") and half of the third ("under F′ it copies d with it"). It has no rule for commit, for the empty absorb, or for restart. SF N8 cites "R6 requires cloning d", but R6's text does not mention cloning.
- CF 2.1: "The normative text is soundness-final.md Sections 1 and 2."
- SF E0, read literally: "Every absorb of a byte string m into the transcript sets d := …". The empty absorb at `proof_stream.rs:945-949` is an absorb of the empty string on the prover only. Toy A's `commit_sponge_only` control shows the result: rejected 20 of 20.
- Fix: one document must hold all of A1, A10 and A11.

### B6 (S). Admission and the policy are specified only in CF

- CF Definition A and Section 2.4. SF has R8 and the phrase "retry policy P_256" with no definition.
- SF 7.3 uses the policy's query count without stating the policy.

### B7 (S). What the toys do not cover

- Toy A covers one quotient-free fold with objects t, e, H1 and resp. Its docstring: "Batched rows (104''), (103''), (106') and (48)". It has no F1, F2 or H2 object, so no (105′) and no (47′). It has no scalar row (100′) or (101′), no lift route ((102′), (104′), unreduced targets), no L2 window, no root loop and no restart. Its tags are `toy/offset-digest/v9` and `toy/offset-xof/v9`. Its chunk is 16. Its messages are `label|repr(data)`, not word-aligned. It has no schedule digest and no version.
- Toy S part 1 derives o^(4), u_t^(5) and u_e^(4) with the real tags and chunk 4096. Part 2 runs (90′) and (92) with no range leaf and no transcript. Part 5 checks the chain algebra over Z_12289 with no oracle.
- No script runs a C1 parameter, the L0/L1 offsets, the scalar row, or P_256. Both documents say so (SF 11, CF 9).

### B8 (E, low). Toy S uses a per-claim bound that is not R7's

- SF 6.1: "B'_0 := max_{d∈A_64, o∈W} |d − o| = 63".
- Toy S line 222: `B0_TOY, B1_TOY = 12, 4` with base 8 and offsets in [−4, 3]. The formula gives 7. The value 12 is max |d − 2o|, chosen so that the k = 2 prover is not stopped by the bound.
- Toy A line 38 computes `BP0 = max(abs(d - o) …)` = 7.
- Effect: toy S's "k = 2 accepts" line is shown for a verifier with a looser bound than R7. SF 6.4 does not say so.

### B9 (O). Coordinate order inside a site

**CLOSED on 25 December 2026** [run: s22, `o10-formulas.txt`]. The answers to the five open points below: (1) row-major, last index fastest, formulas in A2; (2) at trace levels u_e has index (c, i, J) with J the coefficient in R_{d_A}; (3) the group is in the tag only; (4) power basis, coefficient index fastest; (5) yes, the order of π, which already ran in both arms. Two choices that this item did not list were fixed with it: the own-group rule (A2) and, for row (102′), the canonical challenge in R_s evaluated at α with one plane per basis element β_t. The verifier's shifts, with eq the row weights, α the ring-switch point, P(c, v) = c(α)·v(α) at L0 and L1 and P(c, v) = (c·v mod X^{d_A} + 1)(α) at L2 to L5:

```
(104′) / (104″)    + Σ_r eq_r · Σ_{c,i} P(c_{c,i}, u_t[c,i,r])
(103″)             + eq_cons · Σ_{c,i} P(c_{c,i}, u_e[c,i])
(102′)             + eq_cons · Σ_{c,i} c_{c,i}(α) · Σ_t β_t · Σ_u α^u · u_e[c,i,t,u]
(101′)             + eq_trace · Σ_c γ_c · Σ_i L_i · Σ_J tr[J] · u_e[c,i,J]
(100′)             + w_scalar · Σ_c γ_c · Σ_i L_i · Σ_t β_t · Σ_u tail_u · u_e[c,i,t,u]
(105′), (106′), (47′) for F and H:    − Σ_ρ eq_ρ · u[ρ](α)
```

Signs: the A, consistency and scalar rows carry weight +1, the B, D and map rows −1. Not fixed outside C1: a chunked witness was not run; a chain with other than two maps is rejected; other fields get no inner offsets. The text below is s20's, kept as the record of what was open.

- SF R3: "u_e by (g, c, i, t, u) of (100); u_t by the A-image order; u_F and u_H by slice and row; o^(h) by response coefficient."
- CF: no statement.
- Toy A: u_t index `(i * NROW_A + r) * D + k`, u_e index `i * D + k`, u_H1 index `m`, o index `u = j·D + k`.
- Toy S: flat index only.
- Open: (1) the linear order of the tuple (which index varies fastest); (2) u_e at trace levels, where (101) has no (t, u) index; (3) whether the group g is in the tag (E0 has a group field) or in the coordinate index (R3 lists g); (4) the order of coefficients inside a ring element; (5) that "response coefficient" means u = (ring element)·d + coefficient, the order of π. SF 6.1 says "placed on [N_A] in the order of π". CF L4 gives the witness index. They agree only through L4.

### B10 (O). Level field of the tag for successor-commitment objects

- SF E0: "ℓ_s = LE32(level) ‖ LE32(object) ‖ LE32(group) ‖ 0^4". It does not say which level a T_{h+1} object carries.
- SF 8 W1: "x = (d_{F,h−1}, t-tag of level h)". CF Lemma 5.3′(iii): "keyed at F_h^(k\*) with the t, F1 and F2 tags of level h + 1". Toy S: `zq_offsets(d_F4, site_tag(5, OBJ["t"]), 7168)`.
- All three agree: level h+1. E0 should say it. Toy A uses one level for every object.

### B11 (O). The exact position of E_h

Note of 25 December 2026: the implementation takes E_h as the side digest immediately before the OpeningPayload send or receive, on both sides. It did not trace every absorb between the public values and that point [read: s22]. The item stays open.

- SF E1: "E_h is d after the last absorb before v_pub^(h): at L0, the preamble and application messages; at L1, L0's handoff v_W; at L2 to L5, ṽ."
- CF: the same by reference.
- Open: a proof message can be more than one absorb call (a length word, then the bytes: `proof_stream.rs:609-613`). "Before v_pub" should read "before the first absorb call of v_pub". The list of named messages is a second definition. If the code absorbs anything between ṽ and v_pub, the two definitions differ. I did not trace the absorb calls between them.
- CF K5 says C1 draws no claim-batch challenge, so ϑ in the order line is empty at C1. This changes no key.

### B12 (O). What counts as an absorb

- SF E0: "On creation it sets d := SHA3-256(T_DIG)" and "This covers the protocol and session tags, the schedule digest, the statement".
- CF Lemma 1.2: "Creation of the live channel: 3. d := H_dig(T_DIG), then spongefish absorbs the session identifier and the instance".
- Code: spongefish `init` absorbs the session identifier "as ordinary input" (`duplex_sponge.rs:333-338`). It is not a call through Akita's channel.
- Open: whether d is hooked inside the sponge (sees every absorb, including `init` and the preview's construction absorbs) or in Akita's channel (does not see `init`). Both give equal digests on both sides. The choice changes test vectors.
- Open: the hash under the `keccak256-digests` build (`proof_stream.rs:68-69` selects the digest hash by feature). SF fixes SHA3-256.
- Open: m is "the word-aligned bytes exactly as absorbed" (SF). The sponge also zero-pads to a word (`proof_stream.rs:40-44`). Whether LE64(|m|) counts the padding is not stated. Toy S uses 8-byte words. Toy A uses unpadded strings.

### B13 (O). Encoding of the digest additions

- SF R4, R10: "The schedule digest MUST bind …". CF Theorem 3.10: "both sides use one schedule, one profile (50, 2^64) and one version".
- No byte layout, field order or integer width is given. No document says which digest carries the fields: the instance descriptor (`bind_instance`) or the grinding policy bytes (`transcript_grinding.rs:42-55`, which already hold `FOLD_RESPONSE_ATTEMPTS`). The tags for the edit are fixed (`offset-digest/v9`, `offset-xof/v9`); the v9 renamings are implied by "the tags become v9" and enumerated only by toy S (`V9_RENAMES`).

### B14 (O). Rounding of the L5 cap, and how the schedule is produced

- SF 0: "C1 keeps the published caps and multiplies only the L5 cap by 1.1". CF: "L5 1,603,011,704 (published ×1.1, key 2^44)".
- Toy S line 600: `CAPS["L5"] == -(-1457283367 * 11 // 10)`, "rounded up".
- Only the script fixes the rounding. Both documents say the plan came from the patched planner.

### B15 (O). The terminal and the levels before w^(3)

- Terminal. SF R1: "no offsets on … the terminal". SF E1: "T | none | none | none | none. The terminal tests L5's primed rows". CF 2.1: "T, L0 and L1 carry no response offset. T carries no variant Q offset either". CF Lemma 5.3′(iii): "At h = L5 there are none". All agree.
- Open: nothing reads d after F_5. Neither document says whether d is still updated through the terminal's nonce, counter and messages. CF P2 states the preview rule for every stage.
- Before w^(3). Both agree: L0 has E_0 offsets only; L1 has T_1 and E_1 offsets; neither has a response offset. So ẑ_0, ẑ_1, the root t̂ and the lift-route quotient digits are un-offset. CF covers L0 and L1 through the cited bounds ρ_0 and ρ_1 (CF Section 7: "cited argument"). SF needs nothing there.
- F_h when a fold has no proof of work. SF: "F_h is d after fold h's accepted proof-of-work nonce". With 0 work bits the code absorbs no counter (`jolt-transcript/src/prover.rs:148-150`). At C1 every level has work bits ≥ 3, so the wording is safe at C1 only. [run log read]

### B16 (O). How many XOF bytes a chunk requests

- SF E0: no output length. Toy S line 157 and toy A line 102 request 4·8·n bytes per chunk (the worst case).
- An XOF's output is prefix-consistent, so values do not depend on the request length. Cost does: 20,169 Keccak permutations per verification if squeezed on demand, 147,677 if 32 bytes per element are always squeezed. [exact, rate 136 bytes, no rejection]

### B17 (N). Sign of the quotient-free target for the chain rows

- SF E3: "The residual Y_r(α) of (120) gains Σ_i Σ_j u_{i,j} κ_{c_i,α}(j) for the inner offsets … (105'), (106') and (47') use κ_{1,α}(j) = α^j."
- The displayed rows (105′), (106′), (47′) have −u on the right. So Y_r gains −Σ_j u_j α^j there. Toy A line 511: `target += -td * sum(apow[mm] * uh[mm] …)`.
- The sentence does not state the sign for these rows.

### B18 (N). Names

- **The target.** SF (125′): "V_{α,τ1} + γ s_claim = …", the paper's symbol for the unedited target. CF (125′): "claim V^Q + C_bind + γ·s_claim", "V^Q is variant Q's batched target with reduced offset terms". Same object, two names; SF's name hides that the target changed.
- **F′.** SF verdict: "variant Q (inner offsets) and variant F' (response offsets)". CF: "F′ is variant Q plus response offsets." SF later uses F′ for the whole edit ("F′ and P_256 are not implemented"). SF's theorem is "Theorem F" with bound "(F)".
- **C1** is the configuration, and also compatibility condition C1 of Definition 9.2 (SF 6.4: "hypothesis C1 fails as written"; CF 2.2 repeats it).
- **E1** is a specification section, and also extraction condition E1 (SF P14 table).
- **F3** is "Lift overflow through a large block" in SF Section 10, and "soundness.md flag F3" (requests chosen without oracle access) in CF premise M.
- **W1 to W3, G1 to G5** name different findings in the two documents (CF Section 0 lists both sets).
- **ẑ_a.** CF 2.2 uses ẑ_a for the evaluations z̃_a(r_virt). SF E3 and the paper use ẑ for response digits. SF 6.1 uses v_a.
- **r_v / r_virt, m_τ / m_τ1, T** (terminal, key T_h, digit bound T_k).

### B19 (E, outside the four sources). The index note is stale

- `offset/README.md`: "outputs a proof except with probability below 2^-129 … Proved under a model premise, fourteen code layout facts, four codec facts".
- CF: 2^−162.05 at C1, seventeen layout facts, five codec facts.

### B20 (S). An implementer's trap in Stage 2

- SF and CF give "(v_W − ũ(r_2))·m_τ1(r_2)".
- The code builds the linear part from four terms (`stage2.rs:309-342`): `w_eval * (relation_weight + coefficient_packing_weight) + compression_oracle + trace_oracle + physical_l2_oracle`. ũ(r_2) must multiply the first three weights and not the fourth. Neither document maps (125′) to these terms.

---

# Part C. Summary for the author

**What changes.** (Item 8 was added on 25 December 2026.)
1. The transcript keeps a side SHA3-256 digest of every absorbed message. It is never sent.
2. Before a value is decomposed into digits, the prover adds a public offset. The offsets come from SHAKE256 keyed by the side digest and a site tag. The verifier recomputes them. The proof carries none.
3. Offsets apply to the Z_q values t, e and the compression images from L0 on (619,520 values), and to the integer fold responses at L2 to L5 (245,760 values, windows of one low digit; two digits at L2). The root commitment, the setup commitments and the terminal have none.
4. The verifier subtracts each inner offset in the public target of its row. It subtracts the response offset in two places: the relation sum-check (125) by evaluating one public table, and the leaf of the norm sum-check (90) on plane 0. The binding (92) is unchanged. The per-claim bound of the norm check becomes block·63·63.
5. The prover admits on y = z + o for the range and on z for the ℓ2 cap. On exhaustion at any later stage it restarts from the next L0 nonce, at most 256 times.
6. The L5 norm cap rises by 10%, to 1,603,011,704. The L4 and T caps stay.
7. PROTOCOL_VERSION becomes 9. The schedule records (λ_FS, Q_max) = (50, 2^64).
8. At L4, L5 and T the fold-challenge filter accepts a candidate exactly when its operator norm is at most 13. The code's fixed-point test rejects the few candidates it cannot decide; the edit decides them exactly (A15).

**What it costs.**
- Proof bytes: 0 added by count. No offset or digest is sent. The planner prints 73,231 bytes for C1, the published figure. Measured on 25 December [run: s22], unedited / full edit without the exact filter: 70,788 / 70,726 and 70,757 / 70,767 (two random inputs), 70,715 / 70,758 (dig64), 68,507 / 70,727 (all-zero). So within 62 bytes on random and dig64 inputs, and 2,220 bytes more on the all-zero input, where the unedited protocol's data-dependent saving disappears.
- Hash calls, verifier: one SHA3-256 step per absorbed message, over the same bytes the sponge absorbs plus 72 bytes each. A logged unedited 30-variable run has 1,056 absorbing events [run log read; one absorb per event is a guess]. 228 SHAKE256 calls producing at least 2,723,840 bytes, about 20,169 Keccak permutations if squeezed on demand [exact].
- Verifier arithmetic: 619,520 multiply-accumulates for the inner-offset targets, 245,760 for ũ(r_2), 49,152 for õ(r_virt) [exact counts]. Verifier time, measured on 25 December [run: s22]: about 46 ms, against 8 ms for the unedited binary on the same input (about 16 ms with response offsets only). The earlier guess of 5 to 10% was wrong. Whether the time can be recovered was not examined.
- Prover time: the same hashing, plus one window stream and two digest steps per attempt at L2 to L5. The expected number of root phases is at most 1/(1 − 0.4515) = 1.83 by the proved bound [exact from B]. With the exact filter of A15 the Lean-proved bound is B ≤ 0.395613374350, which gives at most 1/(1 − 0.3957) = 1.66. Prover time was not measured; peak memory in the runs of s22 was about 8.6 GB.
- Fiat-Shamir profile: the bound (210) is unchanged term for term. The honest prover's worst-case query count rises from 2^33.8 to 2^41.6, so the least admissible Q_max rises by 7.8 bits. At any common Q_max ≥ 2^42.022 the edit costs 0 bits.
- Module-SIS: the same 35 instances and bits, minimum 169.070. L5 uses 98.6% of its key radius.

**What is proved, and under which assumptions.**
- Acceptance: every proof that P_256 outputs is accepted, for every oracle table (CF Theorem 3.10). Assumes 17 layout facts and 5 codec facts read from the code, and the paper's exact honest identities.
- Abort: P_256 fails to output a proof with probability below 2^−162.05 at C1 (CF Theorem 8.1). Assumes H_FS, SHA3-256 and SHAKE256 are independent random oracles, a request chosen without oracle access, the same code facts, and bounds cited from earlier archive notes (ρ_0, ρ_1, the mask laws, the encoding charge, 498 proof-of-work sites).
- Knowledge soundness: the bound is the paper's (210) plus (213), with the same ε_int, Δ_setup and Module-SIS instances (SF Theorem F). Assumes the paper's model and its quoted results (Theorems 10.17, 10.31, 10.45, 10.46 and the lemmas they use), independence of SHA3-256 and SHAKE256 from H_FS, and Module-SIS at the planner's estimates. A digest collision costs soundness nothing.
- Lean: only the digit laws (11 theorems). Nothing else is formalized. (Revision of 25 December: no longer true. The algebra of acceptance and of the soundness rows is in `Accept.lean`. The abort bound for a Lean model of the fold chain with the exact filter is in `offset/lean-plan/`: all thirteen row statements and the derivation are accepted by Lean in separate files; `theorem81` is accepted with two row hypotheses, each proved in its own file; the single-chain check that removes them is in progress. The precise statement and its trust boundary are in CF, section "Lean status". Acceptance and knowledge soundness remain written proofs.)

**What is not proved.**
- Nothing is implemented. No edited proof exists. Bytes and times are counts and estimates. (Revision of 25 December: superseded. The edit without the exact filter is implemented in one patch and its proofs verify at 30 variables [run: s22]. Not implemented: the exact filter (A15), the restart on a zero tensor factor, the schedule-digest binding in a real format, C1 through the planner. The restart on a field-pool failure is wired only for draws through `grinded_ext_challenges`. No proof of the edit with the exact filter exists.)
- Independence of the three Keccak-based functions is assumed from domain separation. No indifferentiability statement is proved.
- Completeness for requests chosen with oracle access.
- A 128-bit Fiat-Shamir level under (195). This fails for the published protocol too: (Q_max + 1)·ε_int with ε_int ≈ 2^−114.4.
- Offloaded schedules, chunked folds, schedule families, the quantum random-oracle model.
- The code facts were read, and partly checked on dumps of the unedited prover. They are premises.
- The toys run one fold on small rings. None runs the L0 and L1 offsets, the scalar row, the compression chain with the oracle, a C1 parameter, or the restart loop.
- Open specification choices: Part B items B4, B9 to B16. Each must be fixed before test vectors exist. (Revision of 25 December: B9 is closed. SF records B10 to B16 as closed in its E0 and E1 or listed in its Section 2.1 (SF 11.1); this revision did not re-audit them item by item. What SF 2.1 still lists as open: the byte format of the digest additions, now including the filter definition (B13), whether the digest binds N = 256, and the absorb calls around E_h (B11).)
