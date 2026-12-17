# Which second-fold images stay uniform for every root in six blocks?

The earlier [conditional estimate](../reach/README.md) used 164 retained images and additional numerical tests on individual histories. Here we bound the probability of losing a smaller set **over the setup**, separately for each root in the family below. This gives a lower bound on randomness that survives setup reuse. The full L3 and L4 energy and retry question remains open.

The [corrected replay](../reference/README.md) decodes the root response in base 8. This supersedes the earlier 7–31 count. The high-output comparison still uses up to 19 images.

## Result

Use the direct [fp32 30-variable layout](../refs/schedule-catalog.tsv#L94), one claim and one group. The proof stays at 73,231 bytes. Fix a nonzero honest coefficient table, independent of the ideal setup. Allow arbitrary field coefficients in positions 0 through 5 of blocks 800 through 805, each position a polynomial with 2,048 coefficients. Set the remaining entries to zero. This allows up to 73,728 nonzero field entries, including repeated blocks and blocks of deficient rank. The bounds hold separately for each such table. The exceptional set may depend on the table.

Write $T_2[b,a]$ for the image of witness row $b$ under matrix row $a$. Fix the root point up front. Use these indicators.

| Symbol | Value one when |
|---|---|
| $L$ | Some block among 800, 801 and 802 is nonzero. |
| $R$ | Block 805 is nonzero. |
| $P$ | Some nonzero base-128 digit polynomial has index $k$ in 6–11 or 15–20 within a block, where $k=5h+d$ for position $h$ and digit $d$. |
| $E$ | Some root partial opening is nonzero. |

Except on joint mass **below $2^{-127}$**, the following number of images are jointly uniform in $R_{128}$ at the specified exposure, even after fixing every other $T_2$ image.

$$
N=6+4L+6R+5P(1+E).
$$

Thus every nonempty support in the family gives at least six. For $L=R=P=E=1$ the count is **26**. When only $E$ changes to zero it drops to **21**. If $P=0$, the exceptional mass is below $2^{-370}$. With a fresh uniform root point one can use the $E=1$ count while charging an additional $14/q^4$, keeping the total below $2^{-124}$. A fixed user-supplied point does not incur a random-point charge.

An optional variant leaves $T_2[29,6]$ unseen. Then one can keep $N+L+P(1+E)$ images, up to **29**, after fixing all remaining images. The unseen image may depend on the retained ones. It requires separate treatment in a later conditional moment argument.

## Through B2 and the first successful nonce

[The compression comparison](selection.md) goes beyond the initial exposure. In the largest case, 19 images remain uniform even with the entire B2 matrix setup observed. We can compare the actual B2 pair against a fresh uniform pair for the following L3 observables. Bounds below include the good-history indicator in both experiments.

| Observable for $L=R=P=E=1$ | Absolute difference |
|---|---:|
| Normalized raw energy moments 1 through 111 of one proposal | $<2^{-256}$ |
| Joint pass of any fixed set of proposals under the coefficient test | $<2^{-64}$ |
| No accepted response in the first 32 proposals | $<2^{-32}$ |
| Normalized raw score of the first success in that prefix, zero on no hit | $<2^{-31}$ |

The smallest case has a one-proposal comparison below 0.0094. See [all cases](orders.tsv). These bounds measure the error of a distribution replacement. The [rejection calculation](../reference/README.md) bounds both experiments on qualified classes. It leaves the average over earlier histories open. The prefix only appears in the analysis. All 4,096 attempts remain available.

## Experiment and limits

* Use $q=2^{32}-99$, $R_d=\mathbb F_q[X]/(X^d+1)$ and independent uniform base-field words at distinct setup addresses. Repeated addresses reuse the same word. This is an ideal experiment with the [shared address layout](../refs/akita.pdf#page=139), before any computational replacement by a finite seed.
* Use the first ideal L0 response with independent unfiltered 128-bit block draws, or any sampling rule satisfying the fresh-column and cancellation hypotheses in [the proof](argument.md). The L1 rank estimate covers all encodable L1 mask and ordinary-point choices at once. The L0 response in this family fits the digit field. We make no extra claim about passing other admission rules.
* For the **distribution** conclusion, fix coins and observations through the second witness using only the setup outside the designated clean slots. Independent ideal oracle replies at fresh addresses can be sampled in advance. Observe the earlier products, $S_2$, the response and partials computed from $S_2$ and such coins, and D2. Allow conditioning on the stated other images. Leave B2, later responses and any test involving the retained outputs unobserved. Conditioning on the entire public setup would fix the images.
* The probability is a bound on the intersection of reaching this experiment and failing the specified rank certificate. It uses the original draw space. Dividing by the probability of reach would be necessary to state a conditional failure bound given reach. This distinction follows the [stage accounting in Akita, pp. 72–73](../refs/akita.pdf#page=73).
* This does not bound the probability of obtaining the full 164-image certificate, establish the earlier 95 ppm estimate across this family, or prove the [per-response condition](../refs/akita.pdf#page=171). Arbitrary block and position support and the remaining conditional energy estimates are open.

## Evidence

[Mathematical argument](argument.md) · [Compression and selection](selection.md) · [Exact selection checks](pair_checks.py) · [Window construction and exact costs](windows.py) · [Six regression cases](fixtures.log) · [Source record](graph.json)

| What was checked | Scope |
|---|---|
| [Pivots](Pivots.lean) | A triangular set of unit columns gives a joint uniform law on a fixed coordinate fiber. |
| [Grid](Grid.lean) | An injective code in a scalar grid has at most the grid size raised to the dimension of its containing affine space. |
| [Windows](Windows.lean) | Successive separations on different coordinate windows yield simultaneous lifts preserving all designated other rows. |
| [Fresh](Fresh.lean) | Recombine the field lifts along a supplied ring isomorphism and apply [equal-fiber counting](../reach/Retained.lean) to obtain the joint law. |
| [Compression](Compression.lean) and [pair](Pair.lean) | Bounded test comparison under a unit-difference hypothesis and a leakage budget. |
| [Moments](Moments.lean) and [admission](Admission.lean) | Local products give normalized moments. Expand a joint pass and then a first hit, tracking the comparison error. |
| [Axiom report](axioms.log) | All 26 new theorems use only the standard axioms. The finite-law layer uses the [pinned OpenAI modules](../reach/sources.tsv). |
| [Replay](replay.sh) and [log](replay.log) | Rebuild the Lean chain, check the field and packing ranks, enumerate the address sets, compare exact rational costs and run the polynomial examples. |

The application of the generic Lean theorems to the schedule is a written proof with executable checks. The specific ring isomorphism, parameter decoding, input law, address sets and numerical union bound are outside Lean. [The C++ exercise](exercise.cpp) rebuilds the paired signed example, checks agreement with [the earlier implementation](../moving/history.hpp), evaluates a dense test inside this family and covers three singleton inputs and a vanishing root partial. These deterministic regressions do not estimate rare-event probabilities.

Run `bash research/akita-completeness/pivots/replay.sh --fetch` at the root of the local ArkLib checkout with Lake dependencies built. For an offline run set `AKITA_SOURCE_CACHE` to the populated source mirror and omit `--fetch`. The script uses the pinned inputs and hashes them before compiling.

The [IACR Graphify searches](graph.json) located the completeness statement and shared-setup constraints in [Akita](https://eprint.iacr.org/2026/1983). The window and counting arguments here are our own. The related searches did not supply a ready proof of the remaining witness bound.
