import Mathlib

/-! The encoding charge of the L4 fold: `admissionlaw/orbit.md` ("Encoding charge") with the
offset port of `offset/budget/budget.py` (`encoding_bound(True)`), which `offset/completeness.md`
Lemma 7.6 uses as `ε(E*_4) ≤ 0.000157056`.

Main statements, on the definitions of `Model.lean`:
* `C1.encoding_charge`: for every filter, binary layout and legal `S_4`, one L4 attempt has the
  pool give eight masks, all in the inner level set, and the tested value `z_4 + o` outside
  `[-2080, 2015]` with probability at most `Enc.eps (E4 bl s)`.
* `Enc.eps_mono` and `Enc.eps_star`: `eps` is nondecreasing and
  `eps 24558997.5 ≤ 0.000157056`.
* `C1.not_adm4_le`: the split of a rejected attempt that the exhaustion row `Row4ex` needs.

Hypotheses, proved in other slices: `Enc.Facts I` (the inner set lies in the shell, is
symmetric, has mass at least `12/25` of the shell and second moment `(31/128)·Id`;
`Filter.lean`) and `C1.PoolUpper F I 8 172` (the product law of the filtered pool;
`Annulus.lean`).

`lean-check.sh` checks single files, so these blocks are restated with identical text:
`PackedConv.lean` lines 18 to 155, `TopRows.lean` lines 27 to 222 (Maclaurin's inequality), the
definitions of `Model.lean` that the statements read, and lemmas on `pack`, `negMul` and the
cells of `S_4` from `Terminal.lean` and `L4Entry.lean`. `encoding/build.sh` copies them. -/

open Finset

