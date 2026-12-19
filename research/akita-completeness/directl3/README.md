# L3 exhaustion from one column

The general 0.4% bound is open. The new calculation bounds **actual L3 failure** directly. It avoids needing an estimate for simultaneous failure of six sufficient tests. For an arbitrary admitted honest root and ordinary query fixed before drawing the ideal setup and coins, the remaining work can be expressed as one expected cost on one column.

The [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) remains **73,231 bytes**. No new randomness, restriction on admitted roots, retries, verifier checks or proof fields enter the protocol. All results use the [fixed-request experiment](../historymass/README.md#experiment). They concern the joint chance of reaching a stage and then exhausting its allowed attempts.

## What is established

* [One-column reduction](marginal.md). In a calculation with one prospective proposal each at L0, L1 and L2, retain the common setup, shared masks and point. For a uniform analysis column $J$, charge the excess of its physical rejection price over a fixed allowance for its position. Assign zero on earlier stops. An expectation at most **.001492** gives L3 exhaustion below .004. At most **.001413** also covers reaching L3 with a per-attempt pass probability below .02 and the remaining exhaustion tail. The bound works with any inter-column dependence. The expectation under every fixed request still needs a proof.
* [Direct prefix calculation](argument.md). A new fourth-moment bound for the second harmonic of the carried middle digit lowers the energy charge. Under the stated source moment and parity checks, a mean center at most 44,850 and mean squared deviation about 45,000 at most $2000^2$ give exhaustion below .00382 at that prefix. A separate integral bound charges the positive excesses of prices across earlier histories.
* [Shared setup](images.md). The earlier local comparisons remove 126 images from a sufficient test before L2 selection for every root. With the new prices, L3 exhaustion is at most **.003942 plus the probability of reaching the test with $T+D>520\cdot10^9$**. The terms use 174 actual images and the source moments. An alternative sufficient condition is a sixth norm at most $12.7\cdot10^9$ on the specified clipped excess over the reference mean. A bound on either the probability or the norm would suffice.

The [combined test](marginal.md#charging-only-the-remaining-histories) only charges histories that miss the direct check. On those histories an expected excess cost of at most 67 parts per million on the initial law would suffice for L3 exhaustion. A related 63 ppm target would also control the low pass rate relevant to L4. All six examples contribute zero by the direct check. The missing estimate is over the earlier setup and folds for every fixed root.

These are alternative sufficient calculations. Adding their costs together is unnecessary.

## Fixed-history checks

The bounds below hold conditional on the respective reconstructed L2 prefixes. Each prefix still needs to select the L2 response and draw the common point. The earlier comparison is the [previous full-cell calculation](../slices/examples.log) on the same data. The last column reports a deterministic upper cost over placements in the 126 plan, in billions rounded up to two decimals.

| Prefix | Earlier L3 upper bound | Direct L3 upper bound | One-column L3 upper bound | Largest $T+D$ |
|---|---:|---:|---:|---:|
| separate | 0.4389% | 0.3536% | 0.3627% | 518.99 |
| two | 0.4382% | 0.3536% | 0.3673% | 519.73 |
| repeat | 0.4311% | 0.3471% | 0.3602% | 514.04 |
| constant | 0.4283% | 0.3458% | 0.3565% | 512.52 |
| alternating | 0.4398% | 0.3561% | 0.3726% | 516.81 |
| field | 0.4435% | 0.3578% | 0.3702% | 517.53 |

The six histories helped choose the constants. They share setup data and give **no estimate of the remaining probability**. The [direct log](direct.log), [one-column log](marginal.log) and [shared-setup log](images.log) give the unrounded integer checks and their rounding units. A weak one-column test can return the full price. The [deterministic alternative](../blockcover/budget.md#a-deterministic-alternative-before-l2-selection) can instead certify a zero charge on inexpensive histories even with no randomness or rank.

## Relation to the full task

Let $B'=\Pr[R_3,q_3>.98]$ with $q_3$ the actual one-draw rejection probability. On the complement at L3 the first passing draw amplifies downstream raw cost by at most 50. In the [joint L3 and L4 argument](../historymass/README.md#what-remains) use $X'=\mathbb E[1_{R_3,q_3\le.98}x(h)]$ for the same residual L4 energy event there. Retaining its eight-image exception and L4 sampler hypotheses gives
$$
 \Pr[H_3\lor H_4]\le B'+2^{-32}+50X'+.000646.
$$
The previous reservation $2^{-32}$ covers the eight-image exception and $.98^{4096}$ even when omitting the six-label estimates. An exhaustion-only bound does not bound $B'$. Both the earlier honest distribution and the remaining L4 energy need further work. The .004 allocation is a research target within the larger completeness question.

## Verification

From the private research directory run `bash directl3/replay.sh --local`. Omitting `--local` continues into the preceding research chain. Use the existing native fixture toolchain, Python, Lean 4.36 and ArkLib's Mathlib packages.

* [Direct.lean](Direct.lean) has 25 checked lemmas. The [axiom report](axioms.log) records the dependencies. These cover the scalar moment improvements, threshold and exhaustion inequalities, price transfer, finite averages and numeric implications. The physical layout, sampler correspondence, Fourier argument and shared-setup comparison include written proofs and computational checks.
* [spectral.py](spectral.py) uses rational interval arithmetic on both parity grids. [second.cpp](second.cpp) checks 3,072 middle pairs. [controls.py](controls.py) checks the ordered rotations independently at three pairs and exercises the price and retry boundaries. [direct.py](direct.py) checks the entire conditional pricing grid. [images.py](images.py) recomputes the cell prices and sixth-moment budgets.
* Both replays start from the [staged fixtures](../slices/reconstruct.sh). The experimental files stay outside the production Lean imports.

## IACR Search and Graphify

[Search records](graph.json) contain the queries, graph snapshot, claim identifiers, local page links and PDF digests. The following papers motivated the choice of quantities to bound. Their results are not used as assumptions in the calculations.

* [Lova: Lattice-Based Folding Scheme from Unstructured Lattices](https://eprint.iacr.org/2024/1964), [indexed page 19](http://192.168.1.112:8765/v1/papers/2024/1964/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=19). The proof-size discussion uses a tail allowance for a folded witness. Here the quantity charged directly is the exhaustion probability at the existing cap.
* [Algebraic Techniques for Short(er) Exact Lattice-Based Zero-Knowledge Proofs](https://eprint.iacr.org/2019/642), [indexed page 15](http://192.168.1.112:8765/v1/papers/2019/642/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=15). Theorem 3.1 separates honest success from the law of non-aborting transcripts. Here we price an unselected attempt and transfer only its nonnegative excess through first success.
* [Improving LatticeFold+ with ℓ2-norm Checks](https://eprint.iacr.org/2026/721), [indexed page 10](http://192.168.1.112:8765/v1/papers/2026/721/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=10). The paper tracks different norm bounds at successive steps. Here we retain the difference between L3 exhaustion and a low pass rate that increases the cost of reaching an expensive L4 input.
