Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

Slice 24 (L3 row). Lean accepted `theorem L3Row.row3 (K : Pi3.Pi3Kernel) : AkitaOffset.C1.Row3 0.119194` — the model predicate exactly as stated in Model.lean, with the paper's value 0.119194 and no hypothesis other than the structure of named kernel facts of Pi3Rows.lean.

**Errors in the paper proof:** none found. hr.md Lemmas 3.2, 3.3 and Theorem 3.6 all hold for the model's `lay3` layout as used. Nothing in `Row3` is false or unprovable.

**Check**
- Command (from `research/akita-completeness/`): `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/L3Row.lean` (wrapped by `offset/lean-plan/l3row/check.sh`, which first regenerates the file with `build.sh`).
- Exit code 0, wall 186 s, Lean 4.36.0, warnings as errors. Log: `offset/lean-plan/check-l3row.log`.
- `#print axioms` for `row3`, `rowGF_count`, `early_mask_sum`, `late_mask`, `fRow_le`, `X_up`, `X_lo`, `top_moment`, `hazard_avg`, `link_value`, `class_bound`, `class_both`, `psiN_same`, `bin46_same`, `bin47_same`: each prints only `[propext, Classical.choice, Quot.sound]`.
- No `sorry`, `axiom`, `native_decide` or `ofReduceBool` in the file (grep clean).
- Pi3Rows.lean was not rerun and none of its `decide +kernel` blocks were copied.

**The kernel hypothesis**
- `Pi3.Pi3Kernel` has six fields: `coeff_sound`, `total_le`, `rowGF_le_rowP`, `r6_spec`, `r5_spec`, `h1_spec`. Their text is extracted from Pi3Rows.lean by `l3row/extract_pi3.py`.
- Intended discharge: `⟨fun k hk s => Pi3.coeff_sound k hk (Pi3.chk_all k hk) s, Pi3.total_le, Pi3.rowGF_le_rowP, Pi3.r6_spec, Pi3.r5_spec, Pi3.h1_spec⟩`. I did not compile this term, because it needs the Pi3Rows import.
- **What the assembly must handle:** L3Row.lean restates the `Pi3` definitions (`cst`, `term`, `xP`, `upN`, and so on) inside its own `namespace Pi3`, as the single-file check requires. Importing both Pi3Rows and L3Row will therefore clash on names. The assembly has to drop the `Pi3Block` section when it imports Pi3Rows, or rename one side; `build.sh` keeps that block as a separate section.

**Accepted theorems (all in `namespace L3Row`)**
- `row3` — the L3 row: for every binary layout and every `S_2`, P(L2 passes and L3 fails its range test) ≤ 0.119194.
- `rowGF_count` — hr.md 3.2 as an exact identity: the row law on cylinders 0..7 is a count over supports, signs and digits.
- `early_mask_sum`, `late_mask` — the colex mask law of `mask31` on the first eight cylinders; a mask falls outside them with weight at most `2^31 * lateW` out of `2^129`. This links `lateW` to the colex cylinders.
- `rowU_le`, `lowRow_le`, `fRow_le` — coefficientwise domination of a row law by the rounded kernel row `rowP`. `fRow_le` is the field-digit domination, with factor `(2^32/q)^62` per field row.
- `X_up`, `X_lo`, then `Xc_up`, `Xc_lo` — tails of the four low rows, the `nF` field rows and the offset U, from the kernel's `upN`/`loN` of `xP k (4+nF)`.
- `top_moment` — the top-row moment with the legality indicator (cell energy ≤ 14336, via `pack_energy_le`) is at most Ψ(h), over the model's answers, for h = 0.043, 0.046, 0.047 and both signs.
- `hazard_avg` — hr.md 3.3 on a product space.
- `y3_rows`, `rowCell_resp`, `rowCell_fld`, `rowCell_bin`, `rowCell_zero`, `link_value` — the model link: `y3` at coefficient k of position p is the sum of twelve row values plus the offset, with each row identified from `cells lay3`.
- `proj_surj` with `bal_hom` — the answers one coefficient reads are a uniform image of the full answer space.
- `class_bound`, `class_both` — one coefficient of one position, one direction and both directions.
- `classA`, `classB`, `classC`, `pos_bound` — the three position classes:
  - p < 80: six field rows, h = 0.043.
  - 80 ≤ p < 272: five field rows and the binary row, h = 0.046 or 0.047 per `h1_spec`, using `TopRows.binary_row_bound`.
  - p ≥ 272: five field rows and a zero row with moment 1, h = 0.047.
- `sum_positions`, `term_eq`, `late_row` — the sum over 512 positions equals `term k / (2^204 * 10^8)`; each of the 12 masks is late with probability at most `lateW / 2^98`.
- `psiN_same`, `bin46_same`, `bin47_same` — the constants are the same numbers:
  - `psiN h / 2^52` equals the TopRows Ψ values for h = 43, 46, 47 (by `norm_num`).
  - `binTable46` and `binTable47` entries equal `binN 46 k / 2^52` and `binN 47 k / 2^52` for all k < 128 (by `decide +kernel`).
  - `binTable43` is not used, since the h = 0.043 class has no binary row.

**How the proof is put together**
- The event `X3loc` is covered by "some L3 mask is late" (charge 12·lateW/2^98) or "some (p, k) fails with all masks early and L2 passing".
- Each (p, k) gets a two-sided hazard bound, with thresholds 496 above and −529 below.
- The total is `Σ_k term k / (2^204·10^8) + 12·lateW/2^98 ≤ 0.119194`, from `K.total_le`, `K.r6_spec` and `K.r5_spec`.
- Lemma 3.1 enters through the exact low-digit law (`lowRow_le` and `digit_low`), not as a separate hypothesis.

**Numbers**
- Proved 0.119194, equal to the paper's value; no slack used.

**Still needed**
- Nothing inside the slice. The assembly must supply `Pi3.Pi3Kernel` from Pi3Rows and resolve the namespace clash above.

**Files** (all under `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`)
- `L3Row.lean` — generated, 9413 lines
- `check-l3row.log`
- `l3row/build.sh`, `l3row/check.sh`, `l3row/dev.sh`, `l3row/extract_pi3.py`
- `l3row/part0_header.lean` through `l3row/part9z_axioms.lean` — the sources; edit these and rerun `build.sh`

No other file was edited; nothing was committed or pushed.
