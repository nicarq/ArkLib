Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS (with the two open rows as hypotheses, as asked)

Lean accepted `theorem81` on a single copy of the exact-filter model, with every proved row discharged and only `Row3` and `Row5inSExact` left as hypotheses. In the final configuration nothing failed to recompile against ModelExact. Exit code 0, wall time 291 s.

## Recompile problems on the way (all resolved, none is a mathematical problem)
- **`Enc` name clash.** `ResponseDerivation` declares `structure AkitaOffset.C1.Enc`; `L4Attempt` opens the namespace `AkitaOffset.Enc` from inside `AkitaOffset.C1`. With the derivation compiled first, `open Enc` resolved to the wrong one and 66 errors followed. Fix: the derivation module is compiled last.
- **Order of `L3Norm` and `Terminal`.** Both declare `energy_eq`, `Var_eq`, `Var_le_E_sq_sub`, `Var_const_mul`, `uniform_E` with different text. With `L3Norm` first, `Terminal`'s proof broke. Fix: `Terminal` first; `L3Norm`'s proofs compile against `Terminal`'s versions.
- **Same name, different statement, later copy not compiled:**
  - `uPr_fst` in `l5range/partC.lean` (uses `L4Attempt`'s);
  - `count_le` in `ResponseDerivation` (a numeric remark, `27651584 ≤ 50721536 ≤ 4465382391808`; nothing uses it). Its `#print axioms` line now prints `L4Attempt`'s `count_le`.
- **`Request` changes textually**, so every slice that restated it had its copy removed and was compiled against ModelExact's. All passed.
- One proof step in the generated model needed rewording (`add_le_add_right` hit the recursion limit on `C1Spec.Phase`).

## Final theorem, verbatim (`AkitaOffset.C1`, in `Theorem81.lean`)
```lean
theorem theorem81 (W : WireR) (h3 : Row3 0.119194)
    (h5s : Row5inSExact (49117995 / 2) (12611 / 100000) (17398 / 10 ^ 5)) :
    AbortBound (C1DerivedR W) :=
  abortBound_R W (abortBoundIdeal_exact h3 h5s)
```
`#print axioms`: `'AkitaOffset.C1.theorem81' depends on axioms: [propext, Classical.choice, Quot.sound]`

Also accepted, same axioms:
- `theorem81_exact (W) (h3) (h5s) (x : (C1DerivedR W).Request) : uPr (…derived abort…) ≤ Bexact ^ 256 + epsPow + epsSamp + epsColl`
- `abortBoundIdeal_exact (h3) (h5s) : AbortBoundIdeal C1Ideal`
- `rowTinExact_table (e5 θ5) : RowTinExact e5 θ5 36098785 0.000000000001`
- `epsExact_le_rpow : Bexact ^ 256 + epsPow + epsSamp + epsColl ≤ 2 ^ (-(16205 : ℝ) / 100)`
- `eps_le_rpow' : B ^ 256 + epsPow + epsSamp + epsColl ≤ 2 ^ (-(16205 : ℝ) / 100)`

`AbortBound` is Target.lean's definition, so `theorem81` is stated with `B = 0.451487605665`; `theorem81_exact` gives the same bound with `Bexact`.

## B_exact
`Bexact = 0.395613374350`. Lean checks it is the sum of the twelve rows as taken (`chain_le`, `norm_num`):

| Row | Value | Source |
|---|---|---|
| ρ_0, ρ_1, ρ_2 | 0.003279282600, 0.000000001500, 0.008561429385 | EarlyRows |
| π_3 | 0.119194 | hypothesis `h3` |
| T_4in | 0.089525291961 | L3Norm `row4in` |
| T_4ex | 10⁻¹² | L4Attempt |
| T_5in energy | 0.0010581299 | L4Attempt (old table 0.001466622266) |
| T_5in range state | 0.17398 | hypothesis `h5s` (old table 0.229019266418) |
| T_5ex | 0.000015239 | l5range partC (old table 0.000441711531) |
| T_Tin, T_Tex, δ | 10⁻¹² each | Terminal, MaskLawExact, SmallTerms |

## Hypotheses that remain
1. **`h3 : Row3 0.119194`** — for every binary layout and legal S_2, over uniform field cells of S_3 and one L2 and one L3 attempt, L2 passes and the L3 range test fails with probability at most 0.119194. Owner: `L3Row.lean`. `Pi3Kernel` is not used here; it sits inside this hypothesis.
2. **`h5s : Row5inSExact (49117995/2) (12611/100000) (17398/10^5)`** — for every layout and legal S_4 with E(S_4) ≤ 24,558,997.5, over the field cells of S_5 and 4,096 L4 attempts with the exact filter, the first admitted attempt gives π_5(S_5) > 0.12611 with probability at most 0.17398. Owner: `L5Link.lean` (via `RangeLink`; `L4RatioExact` is already proved).
3. **`W : WireR`**, universally quantified:
   - `Msg` (finite, decidable equality), `nonce` with `nonce_inj`, `perm`, `head`, `y0`, `body`;
   - `wperm` (order of response coefficients), `pub` (absorbs after key E_h), `ctr` (accepted proof-of-work nonce as one absorb);
   - `len_le`: at most 75,245 non-empty absorbs on the live channel per root phase. This is the one count read from code.
   - `WireR.nonempty` is proved, so the layout is not vacuous.

No other hypothesis. The filter is no longer a request field: `Request.filter _ := outerFilter`.

## How the check is made sound (route (a), module chain)
- `assembly/build.py` compiles ten Lean modules, each importing the previous one: ModelExact, SmallTerms, EarlyRows, Terminal, MaskLawExact, L4Attempt, `l5range/partC.lean`, L3Norm, ResponseDerivation, Theorem81.
- Each slice file is used unmodified except that every declaration an earlier module already declares is blanked out. The ranges were found from Lean's own "has already been declared" errors and are recorded with hashes in `assembly/strips/*.json`.
- Blanking can only remove proofs, never add them, so each slice's own proofs are checked against the single model copy.
- `python3 -I assembly/build.py report` lists blanked declarations whose text differs from the earlier one: `Request` (expected), the model's assembly theorems in SmallTerms (expected, they are the edited ones), and the seven helper names above.
- `abortBoundIdeal_of_eleven_rows` in SmallTerms is dropped by name, because it states the old sandwich table.
- The 23 GB L5Range computation was not run and is not needed: only `partC.lean` (the `T_5ex` row) enters, and it does not depend on parts A and B. Peak memory stayed at a few GB.

## ModelExact
- `assembly/ModelExact.lean` is generated by `assembly/gen_model.py` from `model/part*.lean`. The script first checks its unedited assembly equals `Model.lean` byte for byte, then applies counted text edits; `diff Model.lean assembly/ModelExact.lean` is 153 changed lines.
- Edits: `outerFilter` added; `Request.filter` fixed; `pi5Exact`, `In5Exact` and the six `…Exact` row predicates added with text copied by script from the slices that proved them; row events, covering and assembly switched to them; `Bexact` added.
- The sandwich definitions (`Filter`, `pi5`, `In5`, `Row4ex` … `RowTex`) are kept, because Terminal's `rowTin_table` is stated for every sandwich filter. `rowTinExact_table` instantiates it at `outerFilter` using `pi5_le_pi5Exact` (new, in Theorem81.lean).
- `abortBoundIdeal_of_rows` is re-proved there with the rows at the values in the table above.

## Thresholds and chaining
- e4 = 49117995/2: L3Norm needs e4 ≥ 3375362830429151595/137438950304 (`e4_ge`, by `norm_num`); L4Attempt needs e4 ≤ 49117995/2 (`le_rfl`).
- e5 = 90098125/2: equals the 45049062.5 L4Attempt needs (`e5_ge`); `row5exExact_table` uses the same literal.
- θ5 = 12611/100000 in `row5exExact_table` and in `h5s`.
- xT = 36098785 in `rowTin_table` and `rowTexExact_table`.
- The predicates chain as `cover_rows` requires: `abortBoundIdeal_of_rows` is applied once with these four values and Lean accepts every argument.

## Check
- Command: `bash offset/lean-plan/assembly/check.sh` (regenerates ModelExact, deletes `assembly/build`, compiles the chain with warnings as errors, Lean 4.36.0).
- `Theorem81.lean` starts with `import AxResponseDerivation`, so it is checked by this script, not by `lean-check.sh` on the file alone.
- Exit code 0, wall time 291 s (268 s on the first full run).
- 132 `#print axioms` lines across the chain, none outside propext, Classical.choice, Quot.sound. 0 occurrences of `sorry`, `axiom`, `native_decide`, `ofReduceBool` in the compiled sources.

## When the two workers finish
Add `L3Row.lean` and `L5Link.lean` to `MODULES` in `assembly/build.py` before `AxResponseDerivation`, run `python3 -I assembly/build.py discover --from <module>`, then replace `h3` and `h5s` in `Theorem81.lean` by their theorems. Both restate `Model.lean` text including the old `Request`; that copy will be blanked like the others. I have not tried either file, since neither is finished.

## Housekeeping
- No commit, no push, no agents, no network. No other slice's file was edited.
- `assembly/build/` holds the compiled modules (untracked) and can be deleted.

Files are in /Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan:
- Theorem81.lean
- check-theorem81.log
- assembly/ModelExact.lean
- assembly/gen_model.py
- assembly/part_bexact.lean
- assembly/build.py
- assembly/check.sh
- assembly/strips/
