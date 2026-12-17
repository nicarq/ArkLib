# Early opening selectors at the original proof size

[Opening law and four rows](openings.md) · [Shared setup rank](rank.md) · [Probability calculation](energy.md) · [Replay and sources](review.md)

The [previous calculation](../denseb/argument.md) fixed early opening points to zero. Here the root point, both outgoing ordinary points, the tensor row batch and the tensor endpoint vary. This restores the early partial evaluations, both opening commitments, their high halves, the L1 carrier quotient and both opening compression layers. It keeps the [73,231-byte fp32 profile](../refs/schedule-catalog.tsv#L94). The calculation changes no proof bytes, rejection rule, protocol cap or verifier check.

## Two different statements

**Why four rows appear.** Use the fixed 56-entry root with uniform independent points in the direct ideal experiment. The joint probability of reaching the S2 construction and missing any of rows 12, 13, 14 and 23 is at most
$$
 64/(2^{32}-99)^4+(2^{32}-99)^{-2048}<2^{-121}.
$$
This follows from the [placement and fresh-slot proof](openings.md#four-extra-active-s2-rows). It does not depend on a sample of histories. For an externally fixed root point with the two specified nonzero partials, the 64 improves to 36. The claim about these four rows need not hold at a deliberately degenerate point.

**What passing histories imply.** Fix the [specified earlier observations](rank.md#observation-order), leaving the unobserved setup random. Assume first-proposal success at L0, L1 and L2, nonzero tensor factor, the stated 29-row geometry and rank checks, the fixed coefficient-table test and the numerical inequalities at the end of the [energy calculation](energy.md#completing-the-two-fold-bound). Use the ideal sampler, L4 covariance and pool hypotheses there. Then the probability of full B2 and L3 image rank and success of both L3 and L4 nonce searches together is at least **99.8727%**. This estimate integrates the raw score with the partial-opening energy. There is no imposed raw score ceiling in this result.

The four-row estimate gives no bound on the chance that every other condition passes. The two probability statements cannot be multiplied to infer unconditional success.

## What the computations establish

All [eight additional independent draws](samples/trials.jsonl) passed the predeclared [structural test](plan.md). In each, 216 high columns common to five setup rows support rank 29 in both field components. Thus 145 high images remain uniform given the earlier observations. The fresh digit planes reach all 512 positions. The low directions preserve 2,555 ordinary B1 and D1 equations together. The [development perturbation](construction.log) changes 18,427 field words, preserves all 300 T2 images and the earlier products, and moves B2.

| Calculation | Active S2 rows | Fresh positions | Conditional L3 and L4 lower bound |
|---|---:|---:|---:|
| Previous sampled masks, zero selectors | 25 | 504 | 99.5531% with the earlier raw cutoff |
| Same setup and masks, sampled points | 29 | 512 | 99.8801% |
| Eight fresh setups, masks and points | 29 in each | 512 in each | 99.8776% to 99.8911% |

The table compares different sufficient events and inequalities. The improvement in the lower bound does not measure the effect of changing the opening points on actual success. The new numbers come from [conditional inequalities](results.jsonl), not observed nonce success rates. The experiment models independent labels and does not assume residual setup entropy given a public seed.

## Remaining gap

For this root, the next question is when the remaining 25 rows and the four new rows are jointly independent on the allowed columns. The lowest reserve margin occurs in group 5 at the fourth count, 33 against a requirement of 33. A useful next step is to let the six root blocks move, recompute the overlapping D0 and B0 reads, and replace the fixed reserve order by a test that adapts to public support before exposing the high images. Dense inputs, arbitrary caller-chosen witnesses, failure outside the sufficient tests and all later folds remain open.
