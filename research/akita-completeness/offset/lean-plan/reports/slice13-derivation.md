Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS (with two flagged trust boundaries: the hash idealisation, and an abstract transcript layout `Enc` that is not instantiated from the real E1 site table)

Base dir R = /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness

## 1. Can `DerivedChainModel` express the real derivation?
Yes. No corrected structure is needed. One limitation shapes the instance: `Request = C1.Request` carries no transcript, so the absorbed-prefix layout has to be supplied separately. The instance is therefore a family `C1Derived E`, indexed by a layout `E : Enc N`.
- `Derive := (Option (Dg × E.Msg) → Dg) × (Dg × OffLab → Chunk 4096)`, the two random tables.
- `runDerived` runs `C1Ideal.run` on the non-offset answers of `Pre`/`Phase` with every offset coordinate replaced by the derived offset.
- The original offset coordinates of `Pre`/`Phase` stay in the probability space and are never read by `runDerived`.

## 2. No error found in the paper proof of Lemma 1.1
Three differences between the Lean proof and the paper's write-up:
- **Sequential sampler.** The E0 sampler in soundness-final.md is sequential within a chunk (each element starts at the word after the last word its predecessor read), not fixed 8-word slots. I modelled it literally as `Samp.seqCap`. The freshness that the paper's M_1 → M* step relies on is proved as a bijective rearrangement, `Samp.seqBlocks_bal`.
- **One-sided only.** Lean proves the bound for the abort event, which is what Theorem 8.1 uses. `Deriv.transfer` holds for any event of the ideal-format run, but no two-sided statistical-distance statement is proved.
- **Collision event.** It covers only the digest chains of the offset keys, a subset of P_256's H_side queries. The hypothesis `count ≤ N` is thus weaker than Lemma 1.2's N_d and is implied by it.

## 3. Idealisation taken for the hash functions (trust boundary)
- **H_side** is a uniform random function on `Option (Dg × Msg)`, with `Dg = Fin (2^256)` and `Msg` an arbitrary finite type. `none` is the creation input T_SIDE; `some (d, m)` is T_SIDE‖d‖LE64(|m|)‖m. The side digest `dig` is the left fold of H_side over the absorbed messages.
- **H_off** is a uniform random function `Dg × OffLab → Chunk 4096`. `OffLab` is four 32-bit fields (level, object, group, chunk index j); a chunk is 32,768 32-bit words (131,072 bytes).
- **Independence.** H_side, H_off and all other answers (the non-offset parts of `Pre` and the phases, i.e. the H_FS/H_setup answers) are independent and uniform, as a product space. This is model M.
- **Not in Lean:** the reduction from one Keccak-f[1600] random permutation to independent oracles (s09: sponge indifferentiability, rule R11 that the session identifier is not T_SIDE or T_OFF). The request is fixed before the answers are drawn; the adaptive case (s10 Theorem A) is outside.
- **Layout hypotheses.** The fields of `Enc N` are assumptions about the protocol (E0/E1; K4, the fold-0 nonce is in the prefix), not derived from code:
  - `addr_inj`: distinct offsets are distinct (chunk, position) pairs.
  - `rank_lt`, `pre_past`: a key's prefix reads only offsets of earlier-ranked keys.
  - `sep`: distinct H_off inputs differ in prefix or label, whatever the answers.
  - `count`: the prefix closure of the keys' prefixes has at most N elements.

## 4. Theorems Lean accepted (namespace `AkitaOffset`)
- `fibre_adaptive`: lazy sampling on an eager table; adaptive reads at pairwise distinct keys have balanced fibres.
- `dig_collision_le`: Pr[`dig` not injective on a prefix-closed set T] ≤ |T|² / (2·|Dg|).
- `Deriv.derive_fix`: the derived offsets are a fixed point of the derivation rule.
- `Deriv.transfer`: for a valid derivation with per-element fallback probability ρ and at most N digest evaluations, Pr[Ab on derived run] ≤ Pr[Ab on ideal run] + |ι|·ρ + N²/(2|Dg|), for any event Ab.
- `Samp.uPr_fb`: Pr[8 words all rejected] = (99/2^32)^8, exactly.
- `Samp.samp_bal`: the uncapped sampler with uniform fallback is exactly uniform on Z_q.
- `Samp.seqCap_eq`: the sequential capped sampler equals the block sampler on the rearrangement `seqBlocks`.
- `Samp.seqBlocks_bal`: `seqBlocks` is balanced (a bijection of the chunk).
- `C1.Enc.offsets_spec`: offset i equals `seqCap (Ho (dig Hs (E.pre x a offsets (E.ch i)), E.lab (E.ch i))) (E.pos i)`; this is the derivation rule the model implements.
- `C1.C1Derived_ideal`: `(C1Derived E).toFoldChainModel = C1Ideal`, by `rfl`.
- `C1.card_offIx`: there are 91,652,480 offset coordinates.
- `C1.Enc.nonempty`: `Nonempty (Enc 1)`, so the layout hypotheses are consistent. The witness is a toy layout (one H_off input per offset, all at the empty prefix), not the protocol's.
- `C1.transfer_N`: for every request, derived abort probability ≤ ideal abort probability + epsSamp + N²/2^257.
- `C1.hT (E : Enc N) (hN : N ≤ 4465382391808) (x)`: exactly the `hT` hypothesis of `abortBound_of_transfer`, with epsSamp + epsColl.
- `C1.abortBound_derived (E) (hN) (hI : AbortBoundIdeal C1Ideal) : AbortBound (C1Derived E)`.

## 5. Numbers proved against the paper
| Quantity | Lean | Paper |
|---|---|---|
| Offset count D | 262528 + 256·356992 = 91,652,480 | same |
| Per-element fallback | (99/2^32)^8, exact | same |
| epsSamp | 91652480·(99/2^32)^8 | same |
| Collision term | N²/2^257, no factor-2 loss | same |
| epsColl | 4465382391808²/2^257, reached at N ≤ 4,465,382,391,808 | same (Lemma 1.2(c)) |

## 6. What the slice still needs
- **Real layout.** `Enc N` is not instantiated with the actual E1 site table and transcript encoding. `addr_inj`, `pre_past`, `sep` and `count ≤ 4,465,382,391,808` remain hypotheses of the final theorem for the real protocol. Lemma 1.2 (the N_d count) is not proved here; it enters as `hN` together with `E.count`.
- **Ideal bound.** `AbortBoundIdeal C1Ideal` is a hypothesis (`hI`), owned by other slices.
- **Hash reduction and adaptivity.** Keccak permutation to independent random oracles, and adaptive requests, are outside Lean.
- **Reached keys.** The Lean derived run derives offsets for all D coordinates, including keys a run does not reach. This is harmless for the bound and matches the count D.

## 7. Check
- Command, from R: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/Derivation.lean`
- Exit code 0, wall time 9.46 s, Lean 4.36.0, no errors or warnings.
- Axioms: all 14 `#print axioms` lines show exactly `[propext, Classical.choice, Quot.sound]`. They cover `fibre_adaptive`, `dig_collision_le`, `Deriv.derive_fix`, `Deriv.transfer`, `Samp.uPr_fb`, `Samp.samp_bal`, `Samp.seqCap_eq`, `Samp.seqBlocks_bal`, `C1.Enc.offsets_spec`, `C1.C1Derived_ideal`, `C1.Enc.nonempty`, `C1.transfer_N`, `C1.hT`, `C1.abortBound_derived`.
- The file contains no `sorry`, `axiom`, `native_decide` or `ofReduceBool` (grep count 0).
- `Derivation.lean` (3,308 lines) restates Model.lean lines 13–1904 and 2524–2538 verbatim, copied by `build.sh`. No file outside my slice was edited.

## 8. Files
- R/offset/lean-plan/Derivation.lean
- R/offset/lean-plan/check-derivation.log
- R/offset/lean-plan/derivation/build.sh (regenerates Derivation.lean)
- R/offset/lean-plan/derivation/part0_header.lean
- R/offset/lean-plan/derivation/part1_tools.lean
- R/offset/lean-plan/derivation/part2_transfer.lean
- R/offset/lean-plan/derivation/part3_sampler.lean
- R/offset/lean-plan/derivation/part4_c1.lean
