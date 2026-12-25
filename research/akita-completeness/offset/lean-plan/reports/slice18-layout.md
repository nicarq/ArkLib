Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS, with one field proved relative to a stated hypothesis: `count` rests on the absorb bound of Lemma 1.2 steps 1 to 4, which comes from the code and not from the specification.

Base dir R = /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness

## 1. Is any field of `Enc` false or undetermined for the real protocol?

No field is false. No error found in Lemma 1.1 or 1.2. Three things to know first:

- **`count` needs a number the specification does not contain.** soundness-final.md Sections 1 and 2 nowhere bound the number of absorb calls of a transcript. Lemma 1.2 gets 75,246 per transcript from code locations (steps 1 to 4). In Lean this is the hypothesis `Wire.len_le`: at most 75,245 non-empty absorbs per transcript. Given it, `count` is proved with N = 256 · 75,246 = 19,262,976.
- **The Lean count is smaller than Lemma 1.2(a), and that is correct.** The collision event of `Enc` covers only the digest chains of the Z_q keys. The 5 · 6,291,712 preview evaluations and the search copies of (a) and (b) are not on those chains. 19,262,976 ≤ 50,721,536 ≤ 4,465,382,391,808, and `E_C1_a`, `E_C1_c` restate the layout at the (a) and (c) counts.
- **Gap outside `Enc`, in `C1Derived` itself (slice 13): the response offsets o^(2) to o^(5) are not derived.** `OffIx` holds only the 91,652,480 Z_q offsets. The window offsets sit in `At` as ideal uniform answers, so no layout `E : Enc N` can key them at F_h. In model M they come from H_off at F_h on each preview. Covering them needs an extended structure with object-1 sites per attempt and the preview chains in the count; (a) already budgets those. This is a model limitation, not an error in the paper proof.

## 2. Theorems Lean accepted (namespace `AkitaOffset.C1`)

Site table and addressing:
- `slen_total`: the E1 table sums to 619,520 inner offsets. `slen_root` = 262,528 (E_0), `slen_phase` = 356,992 (one root phase).
- `chunks_total`: 168 Z_q chunks per verification; with the 60 window chunks this is the 228 SHAKE256 calls of E1.
- `adr_inj`, `adr_good`: distinct model offsets map to distinct (phase, level, object, coordinate), each inside the E1 table.
- `adr_surj`: every coordinate of every E1 site is a model offset (E_0 sites once, the others once per root phase). With `adr_inj`, the model's offsets are exactly the run's site coordinates.
- `Wire0.ch_surj`: every chunk of every site serves some offset, so `HIn` is exactly the set of H_off inputs read.

The five `Enc` fields:
- `Wire0.addr_inj`: distinct offsets are distinct (chunk, element) pairs; chunk ⌊i/4096⌋, element i mod 4096.
- `rk_lt`: ranks are below depth 11. E_0 has rank 0, T_l = F_{l−1} has 2l − 1, E_l has 2l.
- `Wire0.preK_congr`: a key prefix reads only offsets of keys of smaller rank.
- `Wire0.sep`: distinct H_off inputs differ in label or prefix. Equal labels mean the same site and chunk in two root phases, whose prefixes differ at the fold-0 nonce.
- `Wire.count`: the prefix closure of the key prefixes has at most 19,262,976 elements.

Instance and consequences:
- `E_C1 (W : Wire) : Enc 19262976`, and `E_C1_a W : Enc 50721536`, `E_C1_c W : Enc 4465382391808` through `Enc.mono`.
- `E_C1_lab`: the label of an offset's input is (its level, its object, group 0, ⌊coordinate/4096⌋) and the element is coordinate mod 4096.
- `E_C1_pre`, `preK_phase`: the prefix at a key of root phase n is `head ++ y0 ++ nonce n :: tail` (by `rfl`).
- `lebWord_inj`, `Wire.nonempty`: the LEB128 nonce form zero-padded to one word is injective, and a `Wire` exists, so the hypotheses are consistent.
- `hT_C1 W x`: the transfer hypothesis with epsSamp + epsColl for the protocol layout.
- `abortBound_C1 (W : Wire) (hI : AbortBoundIdeal C1Ideal) : AbortBound (C1Derived (E_C1 W))`.

## 3. Abstractions (fields of `Wire0` / `Wire`, all universally quantified)

- `Msg`: the absorbed form of one non-empty absorb call, any finite type. No byte format is fixed (schedule digest, statement, proof messages).
- `nonce : Fin 4096 → Msg`, injective: an attempt nonce is one absorb call whose absorbed form determines the nonce. Phase n uses nonce n (`ph`).
- `perm`: the coordinate order inside each inner-offset site, any permutation of a canonical order. This is the open choice of soundness-final.md 2.1.
- `head`: absorbs before key E_0, any function of the request and non-offset answers.
- `y0`: absorbs of Y_0 after E_0 (v_pub^(0)); may read E_0 offsets only. It is one function for all phases.
- `body n r`: absorbs of phase n between the keys of rank r − 1 and r; may read only earlier offsets of Y_0 and phase n. This is enforced by masking (`past`), not assumed. It covers the kept nonces of L1 to L5, every proof-of-work counter, and any absorb between ṽ and v_pub.
- `len_le`: at most 75,245 absorbs per transcript (section 1).

Choices I made where the model leaves freedom:
- The flat blocks `Fin 262528` and `Fin 283136` are split in E1 table order (u_e, u_H1, u_H2; then u_t, u_F1, u_F2, u_e, u_H1, u_H2).
- The 384 scalars of a key at L2 and L3 are split as 256 for F1/H1, then 128 for F2/H2.
- A ring element r with coefficient j is coordinate 128r + j before `perm`.
- The model reads these blocks only through opaque request maps, so nothing is lost.

## 4. Remaining trust boundary

Checked against the code only by the earlier run-based audits, not by Lean:
- **Absorb count (`len_le`)**: Lemma 1.2 steps 1 to 4, from s13 code facts and the proof-size model of s14.
- **Fold-0 nonce placement**: that it is absorbed in its own call directly after Y_0 and before F_0, and that nothing before it depends on the phase (K4, K5, E6; event order logged in s12).
- **Key order per level**: E_h, then attempt nonce, counter, F_h = T_{h+1}, then C_{W,h+1} (E1, K4; s12 logs). The side digest and all offsets are specification only; no F′ code exists at 999b59f0.
- **Site lengths**: `soundness/cost.log`, recomputed in s03, s06, s20. Lean checks only the totals and the match with the model's index types.
- **Messages as functions of the model's answers**: that the real absorbed messages depend only on the request, the model's non-offset answers and earlier offsets. This is model fidelity (slice 4, premises K1 to K5, s11).
- **Not in `Enc` at all**: the response offsets (section 1), the Keccak-to-independent-oracles reduction, and adaptive requests, as in the slice 13 report.

## 5. Numbers

| Quantity | Lean | Paper |
|---|---|---|
| Inner offsets per verification | 619,520 | 619,520 |
| Z_q offsets D | 262,528 + 256 · 356,992 = 91,652,480, matched bijectively to site coordinates | same |
| Z_q chunks per verification | 168 (+ 60 window = 228) | 228 SHAKE calls |
| Key-chain digest count | 256 · 75,246 = 19,262,976 | (a) 50,721,536; (c) 4,465,382,391,808 |
| epsColl used | (c), unchanged | (c) |

No slack was used.

## 6. Check

- Command, from R: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/Layout.lean`
- Exit code 0, wall time 13 s, Lean 4.36.0, no errors or warnings.
- All 19 `#print axioms` lines show only `propext`, `Classical.choice`, `Quot.sound` (three show only `propext`, `Quot.sound`). They cover `slen_total`, `chunks_total`, `adr_inj`, `adr_good`, `adr_surj`, `Wire0.ch_surj`, `Wire0.addr_inj`, `Wire0.preK_congr`, `Wire0.sep`, `Wire.count`, `E_C1`, `E_C1_a`, `E_C1_c`, `E_C1_lab`, `E_C1_pre`, `lebWord_inj`, `Wire.nonempty`, `hT_C1`, `abortBound_C1`.
- No `sorry`, `axiom`, `native_decide` or `ofReduceBool` (grep count 0).
- `Layout.lean` lines 11 to 3293 are byte-identical to `Derivation.lean` lines 11 to 3293 (`cmp`), copied by `layout/build.sh`. That range includes `Enc`, `C1Derived` and `abortBound_derived`. No file outside the slice was edited; nothing committed.
- Toolchain note for other slices: at this pin, a hypothesis or term whose type is membership in a closed `Finset.univ` over a product (for example `x ∈ (univ : Finset (Fin 256 × Fin 6))` with `Finset.mem_univ x`) hits "maximum recursion depth". Rewriting the goal with `simp only [Finset.mem_univ, …]` avoids it.

## 7. Files

- R/offset/lean-plan/Layout.lean (4,057 lines, generated)
- R/offset/lean-plan/check-layout.log (ignored by git through `*.log`)
- R/offset/lean-plan/layout/build.sh
- R/offset/lean-plan/layout/part0_header.lean
- R/offset/lean-plan/layout/part1_layout.lean (763 lines, all the new Lean)
