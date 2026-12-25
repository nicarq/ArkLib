Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

**Nothing failed to recompile in the final run.** On the way, two slices needed a name qualified (not a blank) because an earlier module declares the same short name in `AkitaOffset.C1`, which takes priority over the slice's `open`:
- L5Link: `sg` → `L5Range.sg` throughout (L4Attempt's `C1.sg` was picked instead; 26 errors before the fix).
- L3Row line 7932: `card_colexSet` → `ColexLaw.card_colexSet` (ambiguous with `C1.card_colexSet`, same statement); line 7933: `topE` → `TopRows.topE` (ambiguous with L3Norm's `C1.topE`, a different definition).
These are recorded as `RENAMES` and `QUALIFY` in `assembly/build.py`; no slice file was edited.

## Final theorem, verbatim (`AkitaOffset.C1`, in `Theorem81.lean`)
```lean
theorem theorem81_final (W : WireR) : AbortBound (C1DerivedR W) :=
  theorem81 W row3_table row5inSExact_range

theorem theorem81_final_exact (W : WireR) (x : (C1DerivedR W).Request) :
    uPr ((C1DerivedR W).Pre × (C1DerivedR W).Derive × (Fin 256 → (C1DerivedR W).Phase))
        (fun ω => (C1DerivedR W).runDerived x ω.1 ω.2.1 ω.2.2 = none)
      ≤ Bexact ^ 256 + epsPow + epsSamp + epsColl :=
  theorem81_exact W row3_table row5inSExact_range x
```
Lean printed:
```
'AkitaOffset.C1.pi3Kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
'AkitaOffset.C1.row3_table' depends on axioms: [propext, Classical.choice, Quot.sound]
'AkitaOffset.C1.row5inSExact_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'AkitaOffset.C1.theorem81_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'AkitaOffset.C1.theorem81_final_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The two rows are discharged by:
- `pi3Kernel : Pi3.Pi3Kernel`, with exactly the term the L3Row report proposed; it compiled unchanged.
- `row3_table : Row3 0.119194 := L3Row.row3 pi3Kernel`.
- `row5inSExact_range := row5inSExact_final L5Range.even_coefficient L5Range.odd_coefficient (ratio_eq ▸ l4RatioExact le_rfl)`, where `ratio_eq : (1.0083621 : ℝ) = 10083621 / 10 ^ 7`.

## From-scratch run (`bash offset/lean-plan/assembly/check.sh`)
- Exit code 0, wall time 7655 s (2 h 08 min), started 05:46 on 2026-12-25.
- Peak memory 23,882 MiB, in AxL5RangeAB. AxPi3Rows peaked at 21,084 MiB, so it is not a modest-memory module as the brief assumed; the two never ran together.
- 188 `#print axioms` lines, 0 outside propext, Classical.choice, Quot.sound (four Pi3 lines show `[propext]` only). 0 occurrences of `sorry`, `axiom`, `native_decide`, `ofReduceBool` in the compiled sources.
- Log: `offset/lean-plan/check-theorem81.log`.

| Module | Time | Peak |
|---|---|---|
| AxPi3Rows | 6641 s | 21.1 GB |
| AxL5RangeAB | 596 s | 23.9 GB |
| AxL3Row | 142 s | 15.7 GB |
| AxL4Attempt | 83 s | 12.6 GB |
| the other ten | 4 to 63 s each | under 9 GB |

## Blanked duplicates whose text differs
New in this step:
- `Request` in L5Link and in L3Row: both restate the old `Model.lean` request with a filter field; compiled against ModelExact's, as for every other slice.
- `uPr_fst` in L5Link: it restates `l5range/partC.lean`, whose `uPr_fst` was already the differing copy; L4Attempt's version is used.

Unchanged from the earlier report: `Request` (SmallTerms, Terminal, MaskLawExact, L4Attempt, ResponseDerivation), the 15 model assembly declarations in SmallTerms, `uPr_fst` in partC, five helpers in L3Norm (`Var_eq`, `Var_le_E_sq_sub`, `Var_const_mul`, `uniform_E`, `energy_eq`), `count_le` in ResponseDerivation.

All 454 − 1 blanked declarations of L3Row (including the whole `Pi3Block`, 37 definitions) and 878 − 2 of L5Link have text identical to an earlier declaration of that name.

## How the chain is built now
- Fourteen modules: ModelExact, SmallTerms, EarlyRows, Terminal, MaskLawExact, L4Attempt, **L5RangeAB**, L5Rows (partC), L3Norm, **L5Link**, **Pi3Rows**, **L3Row**, ResponseDerivation, Theorem81.
- AxPi3Rows and AxL5RangeAB import only Mathlib and live in `namespace Pi3` and `namespace L5Range`, so no edit elsewhere changes them. AxL5Rows imports L4Attempt and L5RangeAB; AxL3Row imports L5Link and Pi3Rows.
- AxL5RangeAB is `L5Range.lean` up to `end L5Range` plus its eight `#print axioms L5Range.*` lines. `build.py` checks that the rest of the file is byte for byte MaskLawExact's body, `partC.lean` and `partZ.lean`, which the chain already compiles as AxMaskLawExact and AxL5Rows. So the restated MaskLawExact body inside `L5Range.lean` is skipped by range, not by Lean's duplicate errors.
- `bash check.sh --incremental` reuses any module whose rendered text, Lean version and imports' keys are unchanged, and replays its saved output. A run of this after the Pi3Rows pre-compile took 157 s and recompiled only L3Row, ResponseDerivation and Theorem81. Plain `bash check.sh` deletes `build/` and compiles everything.

## STATEMENT.md
`offset/lean-plan/assembly/STATEMENT.md` is written by `assembly/statement.py` after an exit-0 check. Every Lean block is copied by script from `assembly/build/*.lean`, and the axiom lines from Lean's output. It contains the two theorems and `epsExact_le_rpow`; `AbortBound`, `uniformPr`, `uPr`; `B`, `Bexact`, `epsPow`, `epsSamp`, `epsColl`; `FoldChainModel`, `DerivedChainModel`, `C1DerivedR`, `C1Ideal`; `Wire0`, `WireR0`, `WireR` (all fields, since `WireR` extends the other two); `evalOdd`, `Outer`, `Filter`, `outerFilter`, `Request.filter`; and the not-covered list (hash idealisation, abstract messages and `len_le`, model-versus-code on run-based audits, exact filter is not the code's filter at 999b59f0, non-adaptive request, acceptance is a separate paper proof, one configuration C1). It also says that `C1Spec`, `splitE`, `WireR.runOn` and `WireR.streams` are not copied and are taken on trust by a reader who skips the Lean.

## Housekeeping
- No commit, no push, no agents, no network. No slice file or part folder was edited.
- A broad `pkill` I tried on my own Pi3 pre-run was refused by the permission system, so I let that run finish; nothing was killed.
- Two stale shells from an earlier session (looping on `pgrep -f "bin/lean.*b3.lean"`, which matches their own command line) are still alive; I left them.
- `assembly/build/` (untracked) holds the compiled modules and keys; deleting it forces the 2-hour rebuild.

Files are in /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan:
- Theorem81.lean
- check-theorem81.log
- assembly/STATEMENT.md
- assembly/statement.py
- assembly/build.py
- assembly/check.sh
- assembly/strips/AxL3Row.json
- assembly/strips/AxL5Link.json
