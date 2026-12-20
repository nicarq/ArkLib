# What the one-column charge needs from earlier folds

The general L3 bound remains open. The [review and replay guide](review.md) covers the later sparse histories, the full-group calculation and the L4 analysis. The initial six-prefix study below uses the [one-column charge](../directl3/marginal.md). Only [buffer.py](buffer.py) checks its pricing inequalities with integers. The coupling comparisons are floating-point experiments.

## Findings

* **The charge has a cliff.** $D_j(h)$ in [marginal.md](../directl3/marginal.md#moving-the-statistic-before-l2) jumps to the full price once $C(e_j+50)/U$ exceeds the allowance $a_j$. At width 1,291 and allowance .49 it is .0085 at center 47,000, 1.14 at 48,500 and 511.5 at 49,000. The actual price excess at 49,000 is .017. The jump comes from the slope at gap 50, where the penalty is of order $50^4$ and the price step is linear.
* **A buffer removes the cliff.** For a buffer $\Delta$ that is a multiple of 50, put $d=\max(a_j,C(e_j+\Delta+50)/U)$ and take the slope $r_\Delta(k)$ over gaps $g\ge\Delta+50$ only. On a pass the excess is at most $d-a_j+r_\Delta(k)L_j$ by the same two facts used for $\Delta=0$. Energies up to $e_j+\Delta+50$ cost at most $d$. An energy above $e_j+g$ has penalty at least $\mathrm{penalty}(k,g)$. Minimize over $\Delta$ and $k$. [buffer.py](buffer.py) checks each domination inequality in integer arithmetic for six buffers between 500 and 6,000 and reproduces the plain means of [marginal.log](../directl3/marginal.log). The scalar step is [priceCharge](../directl3/Direct.lean) with cap $d-a_j$. The buffered charge is .174 at center 49,000 and 1.33 at 55,000. It leaves the six prefixes unchanged because none of their columns is past the jump.
* **Six observed means are close to the independent model.** With each column's cells replaced by independent reference cells, the buffered mean charge is 1,364 to 1,391 ppm against the 1,498 ppm limit. The actual charges are 1,336 to 1,396 ppm. The 2,400 actual cells per prefix have mean 4,816 and deviation 390 against 4,816 and 397 for the reference.
* **Full dependence inside a column does not fit.** With the cells of each column equal to one reference cell, the buffered mean is 5,478 to 5,663 ppm. The plain charge gives about 3.1 price units. Interpolating between the two reference models would exhaust the 1,498 ppm allowance at roughly 2.5% to 3.3% equal-cell columns, assuming the same mixture in every band. This calculation gives no universal limit on dependence. The [budget analysis](budget/budget.md) uses a convex upper bound to compare dependent laws.
* **The other inputs barely move.** Across the six prefixes the source center $u_j$ varies by at most 30 inside a band and the width by at most 7. The model prices every column at the second-moment cap of 31,617.

| Prefix | Actual | Independent, plain | Independent, buffered | Comonotone, buffered |
|---|---:|---:|---:|---:|
| separate | 1,359 | 1,392 | 1,371 | 5,527 |
| two | 1,376 | 1,385 | 1,364 | 5,478 |
| repeat | 1,350 | 1,394 | 1,373 | 5,533 |
| constant | 1,336 | 1,408 | 1,385 | 5,619 |
| alternating | 1,396 | 1,412 | 1,388 | 5,643 |
| field | 1,387 | 1,416 | 1,391 | 5,663 |

Values are in ppm of the price unit. [coupling.py](coupling.py) uses seven of the thirteen values of $k$, so its actual column is up to 504 ppb above [marginal.log](../directl3/marginal.log).

## What remains for an arbitrary root

One way to establish $D_2\le.001498$ combines two estimates. Bounding the average charge directly under the reached law would also suffice.

1. Universal upper bounds on $u_j$, the width and the second moment over every reachable $S_2$, or a proof that smaller sources only lower the charge.
2. A bound on the joint law of the four or five image cells in one column. Independence gives about 7% slack. Comonotone cells exceed the limit by a factor 3.7. Cells in one column come from images 64 apart, so the needed statement concerns linear dependence among those five sources under the shared setup.

## The response fluctuation

At a typical center the price is below the allowance, so the whole charge is the fourth-moment Markov bound on the response fluctuation plus the Chebyshev bound on the middle remainder.

* **The sampled moments were close to Gaussian values.** [fluctuation.py](fluctuation.py) used 40,000 raw L2 proposals with the colex support law on four prefixes and two columns each. The response-only standard deviations were 789 to 796. The fourth, sixth and eighth norms were within 2.4% of the corresponding Gaussian values. These samples omit the shared partial opening and do not establish a Gaussian tail or the law after nonce selection.
* **Sensitivity to moment bounds.** [moments.py](moments.py) uses independent reference cells and representative column parameters. All five prices are numerical model estimates. The first row uses the existing fourth-norm bounds. The remaining four assume improvements.

| Assumed bound on the fluctuation | Mean charge, ppm |
|---|---:|
| Fourth norm 1,291 and 1,408, as certified | 1,373 |
| Fourth norm reduced by 11%, a target for a joint fourth moment | 1,054 |
| Fourth norm reduced by 18%, near the sampled response width | 889 |
| Sixth norm of a Gaussian with the certified fourth norm | 768 |
| Sixth norm of a Gaussian with the sampled response width | 450 |

  The middle remainder keeps its second-moment bound in every row. With the sixth moment that term dominates, so a larger gain needs a higher moment of the remainder as well.
* **A sixth moment of the first harmonic is within reach of the matching argument.** For $2r$ signed rows without cancellation, average over the $(2r-1)!!$ perfect matchings. With $t$ the sum of the entries at one site, $t^2$ equals the average over matchings of $\sum_{\rm pairs}(x^2+y^2+2(2r-1)xy)$, and $t^4\le r^3\sum_{\rm pairs}(x+y)^4$. So the [fourth-moment step](../harmonics/argument.md#four-first-harmonics) carries over with cross coefficient $2(2r-1)$ and quartic coefficient $br^3$, where $b$ must make $at^2-bt^4$ a lower bound on the cosine loss for $|t|\le32r$. [matching.py](matching.py) evaluates the resulting pair sum at three pair indices of one prefix. For $r=3$ it is 470 to 626 against the main term 416, which inflates the sixth norm by about 3%. For $r=4$ the exponent is negative and the bound is vacuous. An eighth moment needs a sharper lemma than this one.

The quartic term causes the loss. It is the Taylor term of $1-\cos$ and grows as $r^3$. No written proof or Lean lemma exists for the $r=3$ step, and the low digits, second harmonic, remainder and mixed terms have not been treated at sixth order.

## One moment for the whole fluctuation

[single.py](single.py) asks what the reduction would give if a single $p$-th moment bounded the whole column fluctuation, remainder included, with the buffered charge and all four allowances scaled to a mean $a$. Images are independent reference cells. The deviation is that of a Gaussian with the assumed $p$-th norm. No such bound is proved.

| $p$ | Deviation | Best $a$ tried | Exhaustion bound, ppm |
|---:|---:|---:|---:|
| 4 | 1,000 | .75 | 1,048 |
| 6 | 1,000 | .85 | 107 |
| 8 | 1,000 | .85 | 16 |
| 8 | 1,200 | .85 | 69 |

The present split, a fourth moment plus a second moment of the remainder, gives about 3,660 ppm. So the split costs about a factor 3 at fourth order. At $p=8$, deviation 1,000 and $a=.85$ a center shift of 1,500 gives 191 ppm and a shift of 3,000 gives 8,576 ppm. Equal reference cells give 5,141 ppm in that model.

## Which L2 witnesses are dangerous

[filler.py](filler.py) replaces the 60 cells of one pair by a few dense cells of a real witness and a chosen filler, then samples the L2 response. The generic low and middle energies are 9,632 each.

* With the other cells zero, the low and middle energies never exceed the generic values. One dense cell gives 4,818 and 972.
* A filler with every entry in $\{0,8\}$ at random gives low energy 14,334 with no dense cell, 11,984 with one, 9,793 with two and 9,636 with four.
* A filler with every entry in $\{0,4\}$ gives low energy 10,748 and middle deviation 1,385 against 560.
* A constant filler leaves the mean middle energy near 9,630 but raises its deviation to between 834 and 1,444 with up to eight dense cells.

So a structured dense witness can raise a column by up to 4,700 and widen it. In this sample four dense cells in a pair restore the generic low digit. A general bound has to show that an honest root cannot produce dense structured cells without also producing several dense unstructured ones in the same pair.

## Dependence between cells

Two facts from the archive locate the possible dependence.

* The four or five image cells of a column come from different blocks and different setup output rows. Given the exposure, the available images of one column are jointly uniform, so only fixed images can depend on each other. See [the variance note](../variance/argument.md#grouping-by-the-physical-image) and [the exposure rule](../reference/argument.md#3-a-way-to-expose-less-setup-for-any-root).
* Each T1 image of rows 0 through 108 is uniform or zero for every fixed root, one row at a time, by [the T0 to T1 argument](../carry/argument.md#from-t0-to-t1-for-every-fixed-root). Joint statements need rank hypotheses.

[copies.py](copies.py) asks whether lost rank hurts the response part of a column. It fills a pair with copies of one uniform cell. The reference with 60 independent uniform cells has total response energy 19,407 with deviation 793.

| Pair content | Total mean | Deviation |
|---|---:|---:|
| One cell copied in all 30 blocks | 19,396 | 794 |
| Copies with alternating sign | 19,387 | 792 |
| Three cells copied ten times each | 19,412 | 796 |
| Copied in 4 blocks, rest zero | 13,978 | 780 |
| Copies of a cell with entries in $\{0,8\}$ | 24,201 | 1,080 |

Exact copies cost nothing in this sample, because every block has its own mask. A mask has 31 signed entries, so its sum is odd and it is a unit modulo 16 in the negacyclic ring. Fewer nonzero blocks lower the energy. Only cells confined to a coset of even numbers raise it. The response part therefore needs generic digits inside single cells, not independence between cells. This is a measurement and an inference, not a proof for every root.

## Reproduction

Stage the fixtures with [reconstruct.sh](../slices/reconstruct.sh), write `inputs.json` with [inputs.py](../exteriorlaw/inputs.py), build the `.second` files as in [check-prices.sh](../directl3/check-prices.sh), then run the eight scripts in that directory with `python3 -B`. `fluctuation.py` takes a comma-separated list of prefixes and a sample count, and `matching.py` takes one prefix. They need numpy. Outputs are [copies.log](copies.log), [single.log](single.log), [filler.log](filler.log), [buffer.log](buffer.log), [coupling.log](coupling.log), [fluctuation.log](fluctuation.log), [moments.log](moments.log) and [matching.log](matching.log).

## IACR Graphify

Eight graph searches of the 12,001-paper snapshot `dae075a2…` on convex order, dependence without independence assumptions and honest abort bounds returned no result that bounds a convex cost of a dependent sum. Two records are worth reading next. Neither was read for this note.

* [LEASH: When LaBRADOR's Guarantees Go Astray](https://eprint.iacr.org/2026/2898), indexed page 5. It proves a deterministic next-layer witness norm bound, the conservative alternative to the estimate sought here.
* [Spherical Gaussian Leftover Hash Lemma via the Rényi Divergence](https://eprint.iacr.org/2023/479), indexed page 7. It disputes the removal of an independence heuristic for linear sums.
