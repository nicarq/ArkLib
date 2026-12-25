Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

## Verdict: FAITHFUL WITH CAVEATS

`theorem81_final (W : WireR) : AbortBound (C1DerivedR W)` is a real, non-vacuous abort bound with the claimed right-hand side, for a hand-written Lean model of the edited protocol at C1. I found no place where the statement is weaker than it reads, and no mathematical error in the written proof within what I audited (Sections 1, 2, 4, 6, 7, 8.1 of completeness-final.md; E0, E1, E6, E7, R1 to R12 of soundness-final.md). I ran no Lean; I read the sources and the last completed log.

**Build evidence.** `check-theorem81.log` (started 05:46, `exit code 0, wall time 7655 s`) shows all 14 modules at exit 0, 188 axiom lines, none outside `propext, Classical.choice, Quot.sound`, 0 forbidden words. I recomputed the sha256 of all 14 sources now; each equals the hash printed in that log. `build.py`, the strips and `Theorem81.lean` all predate that run. The rebuild that started at 07:55 is on identical inputs.

## Document errors (put first, as asked)

1. **completeness-final.md "Lean status" and Section 8.1 are stale.** They still say `theorem81` has two row hypotheses, "the single-chain check that removes them is in progress", "exit 0, 291 s", "132 `#print axioms` lines". The log and STATEMENT.md show `theorem81_final` with no row hypothesis, 7655 s, 188 lines. The error is on the conservative side, but the two documents disagree. `reports/slice15-assembly.md` is stale in the same way (ten modules, 291 s).
2. **`Request` docstring in ModelExact.lean is imprecise.** It says the images "may read everything fixed before the key". The value the T_h offsets are added to depends on c_{h−1} and o^(h−1), which are drawn after key F_{h−1}. The type allows this (the images take `St h`) and independence still holds, so the theorem is unaffected.
3. **STATEMENT.md omits three model facts** that the slice reports do record: the tensor-factor stand-in, the placeholder setup scalars, and the assumed zigzag convention (caveats 5 to 7 below).

## Caveats, ranked by how much they limit what can be told to the author

1. **It is a theorem about a Lean model, not about the specification text or the code.** No real `WireR` instance is constructed. `WireR.nonempty` uses `head := []`, `y0 := []`, `body := []`, `pub := []`, `ctr := fun _ => 0`, identity orders. That shows only that `nonce_inj` and `len_le` are jointly consistent. That the real transcript has the built-in shape (head, y0, fold-0 nonce, pub, body; previews = live prefix + exactly `[nonce k, ctr k]`) and that 75,245 holds are code readings.
2. **H_FS is idealised structurally.** Challenge, proof-of-work and field-pool answers are independent coordinates indexed by (phase, stage, attempt, site, counter), not an oracle keyed by absorbed prefix. V2 Lemma 4.2 (distinct inputs, lazy sampling, product shape) is therefore built into the type, not proved. H_side and H_off are genuine uniform function tables and their reduction is proved.
3. **The exact filter is not implemented in any code.**
4. **Abort only, fixed request.** Acceptance (Theorem 3.10) is not in Lean. `x` is fixed before all answers, including the setup scalars; written Theorem 8.1 lets the request depend on H_setup and on oracle values outside its root phases. Here Lean is weaker than the written statement.
5. **C1 and M_0 = 0 are built into the model** (`siteRuns` has no case for block 0), not proved (K5).
6. **Tensor-factor zero is a stand-in:** `tensorZero` is "one of the 94 EOR challenge elements is 0 in F_{q^4}", not the real θ_g formula. Same probability bound, different event.
7. **Smaller modelling choices:** `riceBits` assumes the usual zigzag; the integer response is tested, not the mod-q one; setup scalars `Fin (2^23) → Zq` are a placeholder "no statement reads".
8. **Levels 0 and 1 are abstract.** `build1`, `build2` are arbitrary request maps into types whose every value is legal. This makes the theorem stronger, but Lean says nothing about how S_1 and S_2 are built. The real maps are instances only if real S_1, S_2 always have digits in [−4,3] and [−8,7] after a passed range test (premise L6, L15, L16).
9. **Lean checks ≤ 2^(−162.05) only,** not the digits 162.050187.

## Evidence per item

**1. `AbortBound`.** ModelExact.lean:
```
def AbortBound (M : DerivedChainModel) : Prop :=
  ∀ x : M.Request, ∀ [DecidablePred …],
    uniformPr (M.Pre × M.Derive × (Fin 256 → M.Phase))
      (fun ω => M.runDerived x ω.1 ω.2.1 ω.2.2 = none) ≤ B ^ 256 + epsPow + epsSamp + epsColl
```
- `uniformPr Ω A = #(univ.filter A) / Fintype.card Ω`. All three factors are nonempty, so this is a genuine probability.
- The space is: `Pre` (setup scalars × 262,528 ideal E_0 offsets); `Derive = (Option (Dg × W.Msg) → Dg) × (Dg × OffLab → Chunk 4096)`, the full H_side and H_off tables with `Dg = Fin (2^256)`; and 256 phases of `Front × stage answers`.
- The request is universally quantified, including the witness `s0 : S0` (every value of `Fin 1024 → Fin 2560 → Fin 2048 → Fin 128`, more general than real digit tables).
- Compared with model M: exact for H_side and H_off, easier for H_FS (caveat 2), narrower for the request (caveat 4).

**2. Vacuity and triviality.**
- Abort happens: stage 0 has no block sites and `scan 1` returns `.powFail` when `¬ searchOK 10 (w.2.1 0)`; `runList (.powFail :: _) = none`. `runOn` replaces offsets only (`setW` keeps the `Pw` component), so this survives in the derived model.
- Success happens: the bound is below 1, so some ω gives `some`.
- The run reads the witness (`z0`), the masks (`mask0`, `mask31`, `poolMasks`), the Z_q offsets (`shift` → `mkWit` → `cells` → `foldZ` of the next stage) and the response offsets (`y2`, `y3`, `try4`, `try5`).
- Against the written abort event (Definition A, Section 2.4):
  - Retry structure matches: `Kx h := if h = 0 then 0 else 4095`; `scan` checks the search, then the tests, keeps the first admitted; `siteScan` gives search failure → abort, pool failure or zero tensor → next phase; `runList` over 256 phases.
  - Intervals, windows, caps, pool sizes 172/165/151 → 8/7/5, fold targets `[10,6,4,3,3,3,3]` all match Section 2.5 and E0.
  - I recomputed the 498 sites from `siteRuns`: 16, 288, 180, 1, 7, 4, 2 at g = 1, 2, 3, 4, 5, 8, 12, as in K3.
  - At L1 to L3 `colexSet` returns ∅ for an out-of-range rank, which would be a zero mask. This is unreachable: C(128,31) = 2^98.62 ≥ 2^98. At L0, C(64,31)·C(33,10) = 2^87.09 ≥ 2^87.
  - The candidate chain (`one h := h ≤ 3`) is a proof device; `runC_follows` and `inclusion` are proved.
- Differences that make Lean easier: caveat 2 only. Stronger: arbitrary `S0`, `build1`, `build2`, images, non-causal `Front`, every `perm`/`wperm`. Different: caveats 6 and 7.

**3. Request-quantified maps.** `Request` has fields `s0, unrank0, binLay3, binLay4, build1, build2, imgT2 … imgE5` and no proposition field.
- `L0Unrank` asks only for cardinalities 31 and 10 and disjointness.
- `BinLay` is any bijection `Fin 192 × Fin 128 ≃ Fin (384+384) × Fin 32` (24,576 on both sides).
- Rows are stated `∀ (U : L0Unrank) (s : S0)`, `∀ (bl : BinLay) (s : S2)`, and so on.
- Type-level restriction on the real protocol: the images must factor through `(Pre, Front, S_h)` (and T_h cells for E_h), and must not read stage-h attempt answers. This agrees with the key order of E1 and L12 but is not checked by Lean.

**4. Legality.** No dangling assumption.
- `lift_one` takes `hrow : ∀ f s, Good s → uPr (M.W h) (Bad f s) ≤ c`, and `Ev1` carries `Good s`.
- In `cover_rows`: `Legal4` comes from `legal4_of` (`reach4` gives `ok3`, which is `InRange (-528) 495` on `s4.y`); `Legal5` and `Legal6` come from `try4_legal` and `try5_legal`; the energy and π_5 conditions come from `by_cases`, with the failing branch being the entry event (`XE4`, `XE5E`, `XE5S`, `XET`).
- Each `…_le` discharges the row hypotheses with `hs.1 hs.2`.
- Thresholds are applied once in `abortBoundIdeal_exact` at 49117995/2, 90098125/2, 12611/100000, 36098785, with `e4_ge`, `e5_ge` by `norm_num`.
- The twelve row values sum to exactly 0.395613374350 (I re-added them).

**5. Derivation.**
- `decX` gives every Z_q offset as `capB (seqBlocks (Ws (.inl (W.ch i))) (W.pos i))` and every response byte as `byteAt (Ws (.inr (W.chw i))) (W.posw i)`.
- `OffIx = Fin 262528 ⊕ (Fin 256 × PhIx)` has 91,652,480 elements, in bijection with the E1 site coordinates (`slenN` matches the E1 table entry by entry; `adr_inj`, `adr_surj`, `card_coords`).
- `WinIx` covers every attempt of L2 to L5.
- `zoff_spec` and `woff_spec` state each offset as `Ho (dig Hs prefix, label)` with the sequential capped sampler `seqCap` (first word below q, else the eighth mod q, next element starts after) and bytes `b`, `b mod 32`, `b mod 64`; this matches E0.
- `dig Hs π = π.foldl (fun d m => Hs (some (d, m))) (Hs none)`.
- `runOn_unread` proves that the ideal Z_q offsets `v` and the ideal window parts are not read.
- Labels and ranks follow E1: `rk l o = if o ≤ 4 then 2l − 1 else 2l`, object 1 for responses.
- `len_le`, `nonce_inj` and the masking by `past`/`aM` are satisfiable by a causal real transcript; the wire functions receive more than causality allows (all of `NonOff`), which only generalises.
- The collision term covers 27,651,584 chain digests (`countX`), below the count in `epsColl`.

**6. Filter.** `evalOdd c k = Σ_j c_j · exp(π·i·(2k+1)·j/128)` for k < 128 runs over exactly the 128 roots of X^128 + 1. `Outer c := ∀ k, ‖evalOdd c k‖ ≤ 13`. `outerFilter.acc := Outer`, `Request.filter _ := outerFilter`. `poolMasks` keeps the first W candidates with `inRange31 c ∧ acc (mask31 c)`, else `none`. This is E7 for the mask as the model's decoder produces it.

**7. Constants.** `B = 0.451487605665`, `Bexact = 0.395613374350`, `epsPow = 6419200 * Real.exp (-128)`, `epsSamp = 91652480 * (99 / 2 ^ 32) ^ 8`, `epsColl = 4465382391808 ^ 2 / 2 ^ 257`. All equal the written values (6,419,200 = 256·25,075; 91,652,480 = 262,528 + 256·356,992; count (c)). `eps_le_rpow'` and `epsExact_le_rpow` give ≤ `(2:ℝ) ^ (-(16205:ℝ)/100)`. My floating-point recomputation gives 2^−162.0502.

**8. Assembly mechanism.** Safe.
- Blanking only deletes text. Every surviving declaration is elaborated and kernel-checked in an environment where each fully qualified name has one definition, with warnings as errors. So no unproved statement can become accepted.
- The only possible harm is meaning drift: a name denoting a different declaration than the reader assumes. For the final statement I checked this by script over the 14 rendered modules. Every definition in the cone of `AbortBound`, `C1DerivedR`, `WireR` is declared first in ModelExact (0 blanked, imports only Mathlib) or in the unblanked part of ResponseDerivation.
- Of ResponseDerivation's 229 blanked declarations, every def, abbrev and structure resolves to ModelExact's namesake. The only one whose earlier namesake is elsewhere is `count_le`, an unused arithmetic remark; its `#print axioms` line reports L4Attempt's theorem.
- No short name used in that cone is declared in a namespace that would take priority.
- Differing-text duplicates:
  - `Request` (every slice): the old copy has `filter : Filter`; ModelExact's is used, and the unblanked ResponseDerivation text never uses `x.filter`.
  - `uPr_fst` (L5Rows, L5Link), five variance helpers (L3Norm), and the model's own assembly theorems in SmallTerms: all are theorems, consumed only through their actual types.
- `RENAMES`/`QUALIFY` touch only proof text in L5Link and L3Row, whose results enter through `row5inSExact_final : … → Row5inSExact e4 (12611/100000) (17398/10^5)` and `L3Row.row3 : Pi3.Pi3Kernel → Row3 0.119194`, type-checked in Theorem81.lean.
- The five `Bernstein.*` names declared in several modules are `private`.
- `statement.py` copies its Lean blocks from `build/*.lean`.

**9. Unsupported statements.** None in STATEMENT.md; its "What the theorem does not cover" is accurate but incomplete (document error 3). completeness-final.md "Lean status" is stale (document error 1), otherwise supported.

## Files
- /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/Theorem81.lean
- /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/assembly/ModelExact.lean
- /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/ResponseDerivation.lean (model definitions at lines 2104, 2492–2730, 2994–3094, 3297–3404, 3663–3812, 4091–4141, 4220–4567, 4740–4759, 4853–5194)
- /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/assembly/build.py, statement.py, STATEMENT.md, strips/
- /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/check-theorem81.log
- /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/completeness-final.md (stale: lines 62–120, 786)
- Scratch only: /tmp/audit81/
