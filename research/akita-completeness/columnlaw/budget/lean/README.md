# Lean check of the three inequalities of budget.md, section 2

All three inequalities of [budget.md, section 2](../budget.md#2-three-inequalities) are proved in [Budget.lean](Budget.lean), with no `sorry` and no new axiom. Three points where the Lean statement and the note differ are listed under [Differences](#differences-from-the-note). The largest is that Model A is stated for a comonotone pair on a finite sample space, not for the quantile pair $(F^{-1}(U),G^{-1}(U))$.

Not formalized: the sentence "Both bounds are attained when all marginals are the reference", the moment bound at the end of section 2, and every number of the note.

## Setting

Finite laws. A law is a finite type `Ω` with real weights `p : Ω → ℝ`, and a cell is a function `Ω → ℝ`. The mean of `f` is `∑ ω, p ω * f ω`. This is enough for the note: a cell energy takes finitely many integer values. The reference cell $Y$ is a finite type `Λ` with weights `r` and values `y`. Independent copies $Y_1,\ldots,Y_n$ are the coordinates of `Fin n → Λ` with weights `∏ i, r (l i)`.

The cost `c` is convex and nondecreasing on all of ℝ (`ConvexOn ℝ Set.univ c`, `Monotone c`). A cost that is convex and nondecreasing on the energies $\ge0$, such as the upper cost of the note, extends to ℝ by its value at 0.

Definitions:

* `IcxLE p X r y`: for every convex nondecreasing `g`, `∑ ω, p ω * g (X ω) ≤ ∑ l, r l * g (y l)`. This is $X\le_{\rm icx}Y$ as the note writes it.
* `CondIcxLE p Z X r y`: the law of `X` given the value of `Z` is $\le_{\rm icx}Y$. For every convex nondecreasing `g` and every `ω₀`, the sum of `p ω * g (X ω)` over the event `Z ω = Z ω₀` is at most the weight of that event times the mean of `g (Y)`. Nothing is divided by the weight of the event, so an event of weight zero asks nothing.

## The three theorems

| Sentence of budget.md, section 2 | Lean theorem | Conclusion |
|---|---|---|
| Chain | `chain` | `∑ ω, p ω * c (∑ t ∈ range n, X t ω) ≤ ∑ l : Fin n → Λ, (∏ i, r (l i)) * c (∑ i, y (l i))` |
| Model B | `modelB`, and `modelB_product` with the sample space written out | `… ≤ ∑ a, ∑ l : Fin m → Λ, r a * (∏ j, r (l j)) * c (k * y a + ∑ j, y (l j))` |
| Model A | `modelA` | `∑ ω, p ω * c (∑ i, X i ω + W ω) ≤ ∑ ω', q ω' * c (k * V ω' + T ω')` |

### Chain: `chain`

Cells `X 0, …, X (n-1)` on `Ω`. Hypotheses:

1. `∑ ω, p ω = 1`.
2. `0 ≤ r l` for every `l`.
3. For every `t < n`: `CondIcxLE p (fun ω ↦ fun s : Fin t ↦ X s ω) (X t) r y`. The cell `X t`, given the values of the cells before it, is $\le_{\rm icx}Y$.
4. `c` convex and nondecreasing.

The proof is the note's: `smooth r y g` is $s\mapsto\mathbb E\,g(s+Y)$, `condStep` is the one-cell step, and `iid_succ` identifies the iterated function with the mean over independent copies. `chainFrom` is the same bound started from a base variable. It is used for Model B.

### Model B: `modelB` and `modelB_product`

`k` cells `X i` on `Ω`, and `m` other cells. Common hypotheses:

1. `0 ≤ p ω` and `∑ ω, p ω = 1`.
2. `0 ≤ r l` and `∑ l, r l = 1`.
3. `IcxLE p (X i) r y` for every `i`. Nothing is assumed on the joint law of the `X i`.
4. `c` convex and nondecreasing.

`modelB_product` reads the note literally. The sample space is `Ω × (Fin m → Λ)` with weights `p ω * ∏ j, r (l j)`, and the other cells are `y (l j)`. So they are independent reference cells, also given the `k` cells.

`modelB` holds on any finite sample space. The other cells are `Z 0, …, Z (m-1)`, with one more hypothesis:

5. For every `t < m`: `CondIcxLE p (fun ω ↦ ((fun i ↦ X i ω), fun s : Fin t ↦ Z s ω)) (Z t) r y`. The cell `Z t`, given the `k` cells and the earlier `Z s`, is $\le_{\rm icx}Y$.

Hypothesis 5 holds with equality when the `Z t` are independent reference cells given the `k` cells. That implication is plain from the definition but is not a Lean theorem here; `modelB_product` is the checked form of the note's sentence.

### Model A: `modelA`

`k` cells `X i` and the sum `W` of the other cells on `Ω`, with any joint law. A second finite law `(Ω', q)` carries `V` and `T`. Hypotheses:

1. `0 ≤ p ω`, and `∑ ω, p ω = ∑ ω', q ω'`.
2. `V` and `T` are comonotone: `0 ≤ (V a - V b) * (T a - T b)` for all `a`, `b` in `Ω'`.
3. `IcxLE p (X i) q V` for every `i`.
4. `IcxLE p W q T`.
5. `c` convex and nondecreasing.

In the note `V` has the law of $Y$ and `T` the law of $Y_1+\cdots+Y_{n-k}$. Hypothesis 3 is then the note's marginal assumption. Hypothesis 4 holds because the other cells are independent reference cells among themselves, so `W` has the law of `T`.

The proof follows the note. `comonotone_split` and the pointwise bound in `comonotone_icx` are the subadditivity of the stop-loss $\mathbb E(x-d)^+$, with equality for a comonotone pair. `icx_of_stopLoss` is "equal or smaller expected shortfall at every level is the order $\le_{\rm icx}$". It rests on `stopLoss_decomposition`: on a finite set of points a convex nondecreasing function is a constant plus a nonnegative combination of stop-loss functions.

`comonotone_value` shows that two comonotone pairs with marginals below each other in both directions give the same mean cost. So the bound does not depend on which comonotone pair is used.

## Differences from the note

1. **Model A uses a finite comonotone pair, not $(F^{-1}(U),G^{-1}(U))$ with uniform $U$.** The quantile pair lives on $[0,1]$, outside the finite setting. Two facts connect them and are not in Lean: the quantile pair is comonotone with the marginals $F$ and $G$, and its law can be put on a finite sample space with real weights. `comonotone_value` covers the rest, for finite pairs.
2. **Model B is proved by Jensen's inequality, not by expected shortfall.** For convex `g`, $g(\sum_i X_i)\le\frac1k\sum_i g(kX_i)$, and $x\mapsto g(kx)$ is convex and nondecreasing. This is `sum_icx`. The statement is the note's.
3. **Comonotonicity is asked on all of `Ω'`**, including points of weight zero. Dropping those points from `Ω'` loses nothing.

`chain` needs neither `0 ≤ p ω` nor `∑ l, r l = 1`. They would be true in every use.

## Build

Lean 4.36.0 with the Mathlib of the ArkLib checkout, as for [directl3/check-lean.sh](../../../directl3/check-lean.sh). From this directory:

```sh
bash check-lean.sh
```

The script compiles [Budget.lean](Budget.lean) and [Audit.lean](Audit.lean) with `-DautoImplicit=false -DwarningAsError=true`, refuses the words `sorry`, `admit` and `axiom` in Budget.lean, and compares the output of `#print axioms` with [axioms.log](axioms.log). The audit covers all 26 theorems. Set `MATHLIB_PACKAGES` to use a different checkout’s built packages.

Every theorem in the axiom list depends on `propext`, `Classical.choice` and `Quot.sound` only.
