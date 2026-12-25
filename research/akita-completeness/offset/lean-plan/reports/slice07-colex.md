Saved by the coordinator from the worker's hand-back, because the worker could not write this file.

PASS

Slice 7 (Colex) is proved: Lean accepted `offset/lean-plan/Colex.lean` with exit 0, no `sorry`, no `axiom`, no `native_decide`. I found no error in range.md H1/H2 or in `budget.colex`; every paper number is confirmed, with small slack.

## Main result
`ColexLaw.mask31_law`: for every `F : (Fin 128 → ℤ) → ℝ`,
`(∑ c : Fin (2 ^ 129), F (mask31 c.val)) / 2 ^ 129 = TopRows.maskE F`.

So the model's decoded mask of a uniform 129-bit candidate (98-bit colex rank, 31 sign bits) has exactly the law TopRows uses: support uniform on the union of the 30 cylinders `cyls`, with independent fair signs. `cyls`, `Cyl.fixed`, `Cyl.free`, `suppE`, `maskOf`, `maskE` are copied verbatim from `TopRows.lean` 518-582, and `wLog`, `colexSets`, `colexSet`, `signedMask`, `mask31`, `inRange31` from `Model.lean` (both diffs are empty). They are restated because `lean-check.sh` takes one file.

## Theorems Lean accepted (namespace `ColexLaw`)
**Cylinder decomposition (H2)**
- `sum_colex_lt`: for any `n`, `m` and `m`-set `T`, the `m`-subsets below `T` in Mathlib's colex order are a disjoint union of cylinders, one per `w ∈ T`.
- `sum_colexSet_prefix`: if `N` sets lie below `T`, the supports of ranks `0..N-1` are exactly those sets.
- `card_below_thr`: exactly `2^98` supports of weight 31 lie below the threshold set `thr = {126, 122, …, 8, 4, 0}`.
- `colex_first_ranks`: `∑ r ∈ range (2^98), F (colexSet 128 31 r) = (cyls.map fun c => ∑ A ∈ c.free.powersetCard c.kk, F (c.fixed ∪ A)).sum`, for any `F` into an additive commutative monoid.
- `colex_first_ranks_suppE`: the same divided by `2^98` equals `suppE F`.
- `colexSet_injOn_first`, `cyl_multiplicity_le_one`, `mem_first_ranks_iff`: ranks below `2^98` give distinct supports, the cylinders are disjoint, and a set is such a support iff it lies in a cylinder.

**Fair signs (H1) and the model link**
- `signs_fair`: `∑ e, F (maskOf A e) = 2^(128 − #A) * ∑ s ∈ range (2^#A), F (signedMask A s)`.
- `mask31_inRange`: every `c : Fin (2^129)` satisfies `inRange31 c.val`.
- `mask31_law`: above.
- `mask31_rows_law`: for independent rows over any finite index type, the expectation of `∏ r, f r (mask31 (a r))` is `∏ r, maskE (f r)`.
- `maskE_sq`, `maskE_cross`: `E c_k² = π_k` and `E c_k c_l = 0` for `k ≠ l`.

**Inclusion probabilities and W\***
- `incl_count`: position `k` lies in exactly `inclCount k` of the first `2^98` supports, so `π_k = inclCount k / 2^98`.
- `suppE_mem`: the same as a `suppE` expectation.
- `incl_eq_budget`: this equals the `budget.PI` formula.
- `sum_incl`: `Σ_k inclCount k = 31 · 2^98`, i.e. `Σ π_k = 31`.
- `wstar_le`, `wstar_real`: for every shift `i`, `Σ_j wLog j · π_{(j−i) mod 128} ≤ 54.407603`.
- `wstar_attained`: the maximum is at shift 1 and equals `17242457540321941940625981548854 / 2^98`.
- `top56_nat`, `top_energy_le`: for `x_k ∈ [0, 256]` with `Σ x_k ≤ 56·256`, `30 · Σ_k π_k x_k ≤ 105744.44`.

## Numbers proved against the paper
| Quantity | Paper | Lean |
|---|---|---|
| Cylinders | 30, `budget.CYL` | the same 30, total `2^98` |
| `Σ π_k` | 31 | 31 exactly |
| `W*` | 54.407603 | exact value 54.4076026540 (Python float), bound `≤ 54.407603` |
| `E z_2²` (completeness.md 7.3, PLAN row 22) | ≤ 105,744.44 | `≤ 105744.44`; exact value 105,744.43982 (Python float) |

No slack was used.

## How Model.lean relates
- **L3 answer.** `At 3 = (Fin 12 → Fin (2^129)) × offsets`, and `y3` reads `mask31 (a.1 r).val`. `mask31_law` gives the one-row law and `mask31_rows_law` the 12 independent rows (`ι = Fin 12`). The same holds for `At 1` (110 rows) and `At 2` (30 rows), which also use `Fin (2^129)`.
- **`inRange31`.** It is automatic for 129-bit candidates (`mask31_inRange`); it only bites in the 130-bit pools of L4, L5 and T, which are outside this slice.
- **`L0Unrank`.** It is an arbitrary request parameter and `Row0` is quantified over every such map, so no colex statement is needed at L0. Nothing here constrains it or depends on it. The "first 2^87 ranks at L0" of L11 is not modelled and not proved.

## Choices and what remains
- "The code's colex unranking" is taken as Model.lean's `colexSet` (rank in Mathlib's `Colex` order via `orderEmbOfFin`). That the Rust unranking equals this map, and the bit order of the signs, stay on the trust boundary (L11, L17).
- H2 is stated as an identity of sums for every test function. This is the form `suppE` and `maskE` consume, and it implies equality of laws.
- Slices 1 and 2 can now replace `maskE` by the model's uniform candidate with `mask31_law` or `mask31_rows_law`. Still to do in slice 15: turn `uPr` over `At 3` into these sums. That needs the offsets factor and the cells layout, which I did not touch.

## Check
- Command, from `research/akita-completeness/`: `MATHLIB_PACKAGES=/Users/nicostudio/develop/Nightstream/external/arklib-handoff/ArkLib/.lake/packages bash lean-check.sh offset/lean-plan/Colex.lean` (wrapped by `offset/lean-plan/colex/check.sh`, which rebuilds the file first).
- Exit 0, wall 20 s, log `offset/lean-plan/check-colex.log`.
- Axioms printed for all 23 main theorems: `[propext, Classical.choice, Quot.sound]` only.
- `Colex.lean` is 990 lines, sha256 `ccc554f7…f3e415`, generated by `colex/build.sh` from `colex/part*.lean`. The table `inclTab` and the report numbers come from `colex/numbers.py`.
- Nothing committed; no other file edited.

All paths below are under `/Users/nicostudio/develop/Nightstream/external/arklib-handoff/work/akita-completeness/research/akita-completeness/offset/lean-plan/`:
- `Colex.lean`
- `check-colex.log`
- `colex/` (`build.sh`, `check.sh`, `numbers.py`, `part*.lean`)
