Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

Slice 20 is closed: Lean accepted `∀ bl3 s, NormLaw (z3 bl3 s)` and, from it, `Row4in e4 0.089525291961` with no hypothesis left. No error was found in the paper proof of Lemma 5.4 Steps 4 and 5, and every constant is the paper's exact one (no row slack used).

**Check**
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/L3Norm.lean` (run by `offset/lean-plan/l3norm/check.sh`, which first reassembles the file).
- Exit code 0, wall time 80 s, Lean 4.36.0, warnings as errors.
- Axioms printed for `core`, `Phi_injective`, `tv_card`, `hSC`, `normLaw_z3`, `row4in`: `[propext, Classical.choice, Quot.sound]` each.
- No `sorry`, `axiom`, `native_decide` or `Lean.ofReduceBool` in the file.
- One option is set: `set_option linter.constructorNameAsVariable false in` on `fiber_le`. That linter itself hit the recursion limit on the lemma; it is a style linter, not a proof option.

**Main theorems accepted (namespace `AkitaOffset.L3`)**
- `normLaw_z3 (bl3 : BinLay) (s : S2) : NormLaw (z3 bl3 s)` — Steps 4 and 5 for the model's `foldZ`, `mask31`, `cells lay3`.
- `row4in {e4} (he4 : 3375362830429151595/137438950304 ≤ e4) : Row4in e4 0.089525291961` — row T_4in, unconditional.
- `core` — Step 5 for any fold of cells "centered digit + other content" under independent colex masks. From layout and energy hypotheses it gives the decomposition `1210582240 + X + Qr` with `E X = 0`, `E X² ≤ (7418961.029176903 + 25524876.707169098)²`, `Qr ≥ 0`, `E Qr ≤ 39879985.9776081`.

**Supporting theorems accepted**
- Step 5b: `E_Fro_cross`, `E_Fro_self`, `sd2_le` (Σd_k² ≤ 1,224,329.299224), `Gm_fro` (≤ 60,945,032,805.4761).
- Step 5a: `Gm_trace`, `trace_eq` (A_j = 392, giving the exact mean 1,210,582,240).
- Step 5c: `am_sq_le` (operator norm 38,440), `am_dep`, `hMC`, `hirrC`, `hnC`, `hmC` (m_e ≤ 10), `count_le` (Σ m_e² ≤ 42,992), `card_Cx` (4,688 digit cells).
- Step 5d: `Wstar_le` (W* ≤ 54.407602653973), `maskfold_energy`, `fold_sq_le` and `z2_sq` (E z_2² ≤ 105,744.4398224), `tau_mean` (E τ² ≤ z²/65536 + 1/4), `hSC`, `E_Qm`.
- Step 4: `cells_eq` and `z3_eq` (the real `z3` is the coupled fold composed with an embedding `Phi`), `Phi_injective`, `coupling_inj`, `card_key` (|H3|/|H'| = (q/2^32)^42240), `tv_card` (1 − ratio ≤ 42240·99/2^32).
- Decomposition: `norm_decomp`, `zc_cast`, `zc_norm`.

**Numbers proved against the paper**

| Quantity | Proved | Paper |
|---|---|---|
| Row T_4in | 0.089525291961 | 0.089525291961 |
| W* | ≤ 54.407602653973 | same |
| E z_2² | ≤ 105,744.4398224 | same |
| Σd_k² | ≤ 1,224,329.299224 | same |
| Mean of ‖z_3‖²_w | 1,210,582,240 (exact) | same |
| Frobenius bound | ≤ 60,945,032,805.4761 | same |
| E Q | ≤ 39,879,985.9776081 | same |
| Operator norm | 38,440 | same |
| Coupling cost | 42,240·99/2^32 | same |

**Slice-11 digit-law facts**
All three are closed inside `row4in` and the shapes match. `f32 = FieldDigits.fE 32 7` holds by `rfl`; `mean32` gives the mean; `var32` gives `vf32`, which `norm_num` shows is within the stated variance bound; `fE_le_32` gives the maximum 1540.

**Two points where the Lean differs in form from the paper (neither is an error)**
- Step 4 re-parametrises more than the field digits. The coupled history also replaces the two low base-16 digits of each `y_2` coordinate by uniform codes, with the top digit as a function `tau(z_2, d0, d1)`. This is an exact bijection with the offset `o^(2)`, so it costs nothing; the whole coupling cost is still the field-digit term.
- The `n ≤ 5` hypothesis holds with room. In the `lay3` layout the top digit in fold column e reads only columns e−1 and e−2 (mod 512), so no two columns read each other and the class has size 1.

**What the slice still needs**
Nothing. For assembly: `L3Norm.lean` is a single-file check, so it restates, by line-range copy with identical text, all of `L4Entry.lean` (lines 10–3679), the body of `FieldDigits.lean` (123–1071), `packenergy/part1_pack.lean` (1–129) and the `TopRows` and `ColexLaw` blocks of `Colex.lean` (24–92, 130–966). `build.sh` fails if those boundary lines move. Its copy of `Row4in` is therefore textually the one in `L4Entry.lean`.

**Files (all under `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`)**
- `L3Norm.lean` (generated, 8,300 lines)
- `check-l3norm.log`
- `l3norm/build.sh`, `l3norm/check.sh`, `l3norm/dev.sh`
- `l3norm/part0_header.lean`, `part1_masks.lean`, `part2_law.lean`, `part3_core.lean`, `part4_layout.lean`, `part5_link.lean`

No other file was edited; no commit, push, agent or network use.
