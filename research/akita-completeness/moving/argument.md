# Moving the sparse root in Akita

**Historical calculations.** The earlier model encoded the root response with radix 128. The schedule uses radix 8. See the [correction and revised scope](../reference/README.md#correction-to-the-root-response) and [seven recomputed cases](../reference/recheck.tsv). Other affected numerical examples in this archive require separate verification.

[Activation proof](activation.md) · [Shared setup rank](rank.md) · [Joint energy bound](energy.md) · [Verification and limitations](review.md)

The [previous construction](../selectors/argument.md) fixed six block numbers, chose the inner slot $k=43r$ and used positive signs throughout. The new argument reads the placement from the root. It permits coincident digit positions across blocks and multiple signed digits in one coefficient. It still uses 56 signed units in six blocks, 10 or 9 in each, at polynomial coefficient zero. The [fp32 dense direct schedule](../refs/schedule-catalog.tsv#L94) is unchanged at **73,231 bytes**. Every new check is for the analysis only.

## Results with different hypotheses

| Question | Result | What the probability covers |
|---|---|---|
| Can moving the root leave too few unused high setup slots? | Below $2^{-27}$ for fewer than eight in any one of five rows | Uniform six-block placement with uniform within-block positions |
| Can one of the four additional witness rows disappear? | $\Pr[\text{reach }S_2\ \land\ \text{any of rows 12, 13, 14, 23 missing}]<0.001118$ | Same placement rule, ideal setup and random ordinary points |
| Once the earlier observations pass the sufficient tests, how reliable are L3 and L4? | At least **99.8511%** jointly for full image rank and both nonce searches | Any fixed allowed placement satisfying the [rank](rank.md) and [energy](energy.md) conditions, with fresh remaining setup and ideal coins |

The activation analysis counts possible placements, including the setup conflicts between different blocks. It applies to the population defined above. It gives no lower bound on the probability that the remaining rank and energy tests pass. In particular the two percentages cannot be multiplied to infer end-to-end completeness.

## What changed in the proof

The calculation can keep the independently varying high images even when other images are dependent. It can preserve a compression product while varying its input slots. It also accounts for the ordinary product coefficients that each group actually controls, including a coefficient first affected by a different group. A projection test replaces the earlier fixed placement of pivots and fresh columns.

| Experiment | First test | Revised test | Evidence |
|---|---:|---:|---|
| Four development labels | 2/4 | 4/4 | [Development results](pilot.jsonl) |
| Eight predeclared additional draws | 4/8 | 8/8 on the same inputs | [Original](fresh.jsonl), [second version](revised.jsonl), [last two recoveries](additional/) |
| Four further draws after freezing the solver | — | 4/4 | [Frozen plan](holdout.md), [outcomes](holdout.jsonl) |
| Two deliberately difficult placements | — | 0/2 | [Controls](controls.jsonl) |

All 16 passing cases retained 140–150 independent images and covered every one of the 512 response positions. One case discarded a dependent image while retaining 144 others. The [individual bounds](results.jsonl) range from 99.8538% to 99.9215%. Only the four final draws test the method on new data after tuning. None of the sample fractions is a proof of typical success.

## Two reasons the general claim remains open

1. [Aligned digits](controls/aligned.root) put all six blocks in 800–805, using inner positions 0–8 in each plus 9 in the first two. The response contributes only to $S_1$ row 0. The D0 digits occupy row 64, the T0 digits are above row 95 and the suffix is in row 109. Thus $S_1$ rows 32–63 are empty for every choice of coins and $S_2$ row 13 is zero. The [computed history](controls/aligned.log) retained 77 high images.
2. [Consecutive blocks](controls/blocked.root) 29–34 have a B0 read union of big slots 319 through 384. It covers every slot of high A2 row 5. The [computed history](controls/blocked.log) retained 100 images from the other four rows. The present argument freezes these high reads entirely.

Both controls generated encodable early proposals in the experiment. A failed certificate says the sufficient proof stopped. It gives no nonce failure or proof-size lower bound.

## Next mathematical step

Start with the consecutive blocks. Keep the ordinary B0 products fixed and allow their high input slots to vary, as the new low correction already does. Measure the image directions that remain modulo these constraints. The aligned case separately requires a probability argument that tolerates missing response anchors. Neither step requires a change to the transmitted proof. Arbitrary dense inputs, setup-adaptive witnesses and the full honest-completeness question remain open.
