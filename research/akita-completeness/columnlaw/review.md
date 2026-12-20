# L3 and L4 results from the column study

This local review covers `akita-l3-column-marginal` from `01cc047df` through `dd7075a91`. It leaves the [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) at 73,231 bytes. **The completeness claim for arbitrary admitted roots remains open.**

See the [follow-up review](../sharedtail/review.md) for the later branch through `033ad2ea3`.

## What the calculations establish

| Question | Evidence | Limit |
|---|---|---|
| Can the original L3 charge be improved? | The [buffered charge](README.md#findings) reduces the charge at centre 49,000 from 511.51 to 0.174 in one example. It preserves the mean on the six saved prefixes. | This improves a sufficient test. The prover makes exactly the same draws. |
| Do sparse inputs clear the target? | The [opening and low-digit calculation](exact/exact.md) raises the count from 44 to 60 out of [70 entries](exact/table.tsv) at 1,492 ppm. | The ten high charges comprise seven `classzero` entries, two copies of `scatter6` and one `few-extreme`. A high charge gives no lower bound on rejection. |
| What dependence is allowed? | [AkitaBudget.modelA and modelB](budget/lean/Budget.lean) compare sums under increasing convex order. [Model A](budget/lean/README.md) needs marginal bounds for each cell and the remaining sum. Model B needs conditional bounds for the remaining cells in sequence. | The buffered price itself fails convexity. Use the [convex upper cost](budget/budget.md). Even marginal domination still needs proof under the actual shared setup. |
| What can be retained across folds? | [Image layout](images/uncovered.md), [setup rows](rowhash/rowhash.md) and [response rows](respcol/respcol.md) identify useful projections. The [corrected calculation](../sharedtail/block14.md) prices block 14 under an interior rank hypothesis. | The multiplier argument is written. The rank hypothesis remains a restriction. The superseded single-phase calculation treats correlated digits separately. |
| Can L4 be handled uniformly over digit arrays? | The [L4 charge](../l4scope/planes/Charge.lean) converts a one-attempt inequality into an exhaustion bound. [The constant row](../l4scope/planes/planes.md#33-locked-cells) gives a large excess even after the pass test. | The sign count is formalized for fixed support and a pattern per coefficient. The all-minus-sixteen row is outside the packed alphabet. [Later stages](../l4scope/l4.md) also consume some of the rejection budget. |

The 70 entries include 54 structured histories, six saved prefixes and ten fixed inputs. The earlier 44 include the zero root by the deterministic top-31 argument. The inputs for `scatter56` and `scatter6` each occur twice. Deduplicating gives 59 passing entries among 68 distinct input bundles. The fraction clearing the test is **not** a probability. The [initial-law target](../directl3/marginal.md) is 1,492 ppm. Its [reached-law alternative](../directl3/marginal.md#moving-the-statistic-before-l2) permits 1,498 ppm. Both concern expectations. The fraction of roots covered by a theorem cannot be read off this table.

## Corrections on integration

* The [original cubic term](../score/digits.md#the-sign-of-the-opening-correction) needs only a one-sided mean bound because the opening has nonnegative third moment. The new opening and shifted routes use a two-sided bound. The original sign argument survives review.
* The 2,985 fallback uses the [direct transform check](../directl3/spectral.py). Rounding the coarser expression $448\sqrt{44.4}$ up gives 2,986.
* The [full-group script](eqweights/fullsize.py) now rounds products upward and checks the inequalities with rational arithmetic. For the superseded single-group layout the resulting bounds are $2^{-80.21}$ per group and $2^{-67.68}$ jointly, conditional on the stated lemmas. The original aggregate display $2^{-67.7}$ rounded in the wrong direction for an upper bound.
* The [response samples](fluctuation.log) measure a few moments on eight prefix-column pairs. They omit the shared partial opening. They cannot justify Gaussian tails or independence after nonce selection.

## Replay

Run the following from the ArkLib checkout with its Lean toolchain, built Mathlib packages and a Python interpreter with NumPy. `PYTHON` and `MATHLIB_PACKAGES` override the defaults.

```sh
bash research/akita-completeness/columnlaw/check.sh
```

The script compiles and audits all 26 budget and 11 L4 theorems, checks numerical inputs and compares all 70 priced entries byte for byte. The [compressed data](exact/fixtures.json.xz) save the pricing inputs, including opening tuples. [Fixture generation](exact/exact.md#reproduction) checks the empty-cell indices against raw bytes. The replay accepts the saved parity, harmonic, residue and opening inputs. Some upstream bounds use floating-point margins. A matching table alone does not verify those assumptions.

For the original six-prefix joint laws use [the budget replay](budget/budget.md#reproduction) with `--couplings-only`. The separate moment optimizations and large L4 simulations are exploratory. Keep the [response review](respcol/review.md) and [setup review](rowhash/review.md) with their respective drafts.

## Remaining proof obligation

For each honest root fixed before setup, bound the expected charge over the earlier folds with the actual shared setup and selection rule. In parallel the L4 argument needs a bound on the probability and cost of poorly mixed histories, including images and partial openings. Neither follows from the fixture count or from the finite-law comparisons alone.
