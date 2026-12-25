Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PARTIAL

The whole π_3 kernel computation finished and Lean accepted it, but the single real-valued theorem "hazard sum ≤ 0.119194 given Ψ and Bin_k" is not yet stated. What exists is its two halves (`coeff_sound` for all 128 coefficients, and `total_le`), plus three unproved links listed below.

**Check.** From `research/akita-completeness/`:
`MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/Pi3Rows.lean`
- Exit 0, wall 6,040 s, CPU 5,746 s user (about 1.6 CPU-hours), log in `offset/lean-plan/check-pi3.log`.
- No `sorry`, `axiom` or `native_decide`. File is 1,559 lines, sha256 `f4bb68d4…b28f73`.
- Axioms printed: `chain_eq`, `slice_eq`, `rowR_eq`, `hazard_sound`, `rowGF_le_rowP`, `exp_bounds`, `coeff_sound`, `chk_all` depend on propext, Classical.choice, Quot.sound; `h1_spec`, `r6_spec`, `r5_spec`, `total_le` depend on propext only.

**No error found in the paper proof.** The s19 note stands: the chosen h are 0.043, 0.046, 0.047, not the labels printed in `l3.log`.

**Design change that made it cheap.** I did not compute 9,216 laws. The eight field-digit laws are each at most 2^28/Q per digit, so a field row is at most (2^32/Q)^62 times the uniform-digit row, coefficientwise. That leaves 128 row laws (one per coefficient k, uniform digits) and 3 hazard checks per k. The cost of this domination is about 9.4·10^-7 on the total, which still fits under 0.119194.

**Measured cost.**
| Instance | CPU |
|---|---:|
| one cylinder chain, exact (772-bit slots, 32,768 slots) | about 2 s |
| one coefficient: 8 chains, round-up repack, three hazard scans | 48 s |
| ten coefficients | 453 s |
| all 128 | 5,746 s |

**Theorems Lean accepted** (namespace `Pi3`):
- `chain_eq`: the kernel's fold over the 80 packing units is the packed product of the unit factors, truncated to 32 hit levels.
- `slice_eq`: the kernel's slice at 31 hits is the packed cylinder law `cylGF cntU 16 c k`.
- `rowR_eq`, `rowGF_le_rowP`: the kernel's row is the row law on cylinders 0..7, each slot divided by 2^678 rounded up. This is the rounding layer; it only rounds up, once per row.
- `repackUp_pack`, `ceil_shift_le`: soundness of that rounding.
- `hazard_sound`: if the check passes, then for every slot s the upper tail times e^{h(s−τ⁺)} and the lower tail times e^{−h(s−τ⁻)} are at most the tabulated constants (thresholds 496 and −529).
- `exp_bounds`: e^{±h} ≤ the 64-bit constants used, for h = 0.043, 0.046, 0.047, proved from Mathlib's series bounds.
- `coeff_sound`: for a coefficient k whose check passes, all six hazard bounds hold (six field rows at 0.043; five at h1 ∈ {0.046, 0.047}; five at 0.047).
- `chk_all`: all 128 coefficients pass (`decide +kernel` each).
- `total_le`: the tabulated constants, with `psiN`, `binN`, `r6`, `r5` and the charge 12·lateW/2^98, sum to at most 0.119194.
- `r6_spec`, `r5_spec`: (2^32/Q)^372 ≤ r6/10^8 and (2^32/Q)^310 ≤ r5/10^8.

**Numbers.** Proved total 0.1191932347 against the paper's 0.119194 (margin 7.65·10^-7) and the certified float figure 0.119192182. No slack from the shared 0.18 is requested.

**What the slice still needs** (none of it is kernel computation):
1. **Field-digit domination.** The exact field-digit counts are not stated in Lean; `fac` takes the digit counts as a parameter and only `cntU` is instantiated. Needed: the eight count tables, and the lemma `rowGF (field counts) Q k ≤ (2^32/Q)^62 · rowGF cntU 16 k` after scaling.
2. **Assembly into one real-valued theorem.** Combine `coeff_sound`, `chk_all` and `total_le` with hypotheses `Ψ(h) ≤ psiN h / 2^52` and `Bin_k(h) ≤ binN h k / 2^52` (the values of `hr/params.txt`), the hazard step (HR 3.3) and the convolution of four low rows, five or six field rows and U. The shape the other slices must supply is exactly those two inequalities at h = 0.043, 0.046, 0.047.
3. **Row law as a count over supports** (HR Lemma 3.2). `rowGF` is defined as the z^31 coefficient of the product of unit factors; its equality with the sum over supports, digits and signs is not proved. Same for `lateW`, which is written with `descFactorial / factorial`, not linked to `Nat.choose` or to the colex law (slice 7).

I estimate items 1 to 3 at a few hundred lines each; that is a guess.

**Files** (all under `offset/lean-plan/`):
- `Pi3Rows.lean`, `check-pi3.log`
- `pi3/gen.py` assembles the Lean file from `pi3/parts/*.lean`, `pi3/total.lean.in`, `pi3/hazard_unif.txt` and `offset/hr/params.txt`; `python3 -I pi3/gen.py 5` writes a one-coefficient file for quick checks.
- `pi3/mkconsts.sh` and `pi3/dump.c` (`annealed.c` plus one printf) regenerate `hazard_unif.txt`. These constants are only targets, widened by 2^-20; Lean checks each one.

The `Pack` section is copied unchanged from `PackedConv.lean` because the check script takes single files.
