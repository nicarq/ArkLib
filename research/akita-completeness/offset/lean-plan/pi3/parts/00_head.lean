import Mathlib

/-! The numerics of the one-attempt range bound at L3, `π_3 ≤ 0.119194` (`offset/hr.md`
Theorem 3.6), as a kernel computation on packed natural numbers.

Source of the mathematics: `offset/hr.md` Section 3 (Lemmas 3.2, 3.3, Theorem 3.6); the program is
`offset/hr/annealed.c`. The `Pack` section is copied unchanged from `PackedConv.lean`, because the
check script takes one file. This file is assembled by `pi3/gen.py` from `pi3/parts/` and
`pi3/total.lean.in`.

What is proved here.
* `rowGF cnt tot k` is the row law on colex cylinders `0..7` as a weighted count: the coefficient
  of `z^31` in the product over the 80 packing units of the unit factors `fac` (hit patterns
  allowed by the cylinder, pair units, fair signs, digit counts `cnt`).
* `rowR_eq`: the kernel's packed row for uniform digits is `⌈rowGF cntU 16 k / 2^678⌉` slot by
  slot (`rowGF_le_rowP`), computed exactly and rounded up once.
* `hazard_sound`, `coeff_sound`: for each coefficient `k` whose check `chkK k` passes, the hazard
  constants `sup_y P[X + U ≥ 496 - y] e^{-h y}` and `sup_y P[X + U ≤ -529 + y] e^{-h y}` of the
  packed law of four plus five or six uniform-digit rows and the offset are at most the tabulated
  constants, with `e^{±h}` bounded in Lean (`exp_bounds`).
* `chk_all`: all 128 coefficients pass. `total_le`: the tabulated constants, the bounds `psiN`,
  `binN` for `Ψ(h)` and `Bin_k(h)`, the factors `r6`, `r5` and the charge `12 lateW / 2^98` sum to
  at most `0.119194`.

What is not proved here: that the exact field-digit row laws `rowGF (field counts) Q k` are at
most `(2^32 / Q)^62` times the uniform-digit law coefficientwise (each field digit has probability
at most `2^28 / Q`), the passage from `coeff_sound` and `total_le` to the real-valued sum over the
positions, and the identification of `rowGF` with the sum over supports (`hr.md` Lemma 3.2). -/

open Finset Polynomial

set_option exponentiation.threshold 2048

namespace Pi3

