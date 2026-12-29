# One free logical cell at each of the 512 L3 columns

Use [tworow.md](tworow.md), with one donor at each column. The donor can come from **different physical rows**. In particular the split version uses only 64 T₂ products, all in the last seven X₂ rows. The result is an implication, uniform in the fixed input and query. The rank and earlier moment tests remain hypotheses. [onerow.py](onerow.py) verifies the numerical implications by rational arithmetic.

## Choices of donor positions

* In the full-row version choose one row among 7 through 10 and use its 64 products as in tworow.md. Put m=1 and U₀=1,281,500.
* In the split version use X₃ row 11 at columns [0,64) and row 10 at columns [64,512). These are exactly the T₂ products with indices [234,298). Put m=2 and U₀=1,166,000. All unused cells, including the remaining T₂ digits of rows 10 and 11, are part of the exterior.

* In the [mixed designs](../universal/bridge.md) use the indicated m=2,3 or 4 rows with a single donor per column. Put U₀=1,281,500−115,500(m−1). The version using four rows only needs two low products in addition to the high-band comparison.

The same nonnegative comparison is required for these 512 cells, each an independent uniform logical radix-16 grid, with the other X₃ cells fixed. In the split case the [seventy-product comparison](../universal/low28.md) would provide the T₂ part. Set aside six of its products before integrating. A [conditional split comparison](../universal/repeatedheld.md) handles both binary layers on repeated blocks. For each mixed design the [longer-prefix comparison](../universal/held.md) supplies both pieces under the specified tests on F and the earlier lift. On repeated blocks the tests for the lower 28 products in the split are open, even though the [42 high products](../universal/high42.md) already have a joint estimate on every repeated block.

Let A have the indicated donor cells at logical means −1/2 and retain the full exterior. U is the total opening energy of all rows except the m used. In the split version let B indicate that the opening point has exactly one Boolean coordinate and it is among axes 6,7,8 with value one. Use B=0 in the full-row version. In a mixed design with a single Boolean coordinate, B is the number of the m designated faces which are entirely on its vanishing side. Otherwise set B=0 there. As in tworow.md use a fixed exterior upper charge Δ on C₃ and a prospective tuple c. Require p₃≥1/40 on the original paths. With the same interpretation of D as in tworow.md require

    E 1_D exp(T(‖Ac‖²−1090000000) + 1024T (U+Δ+229712 B−U₀)₊) ≤ exp(L).

Choose one line with the applicable L. These are alternatives at the original protocol and proof size.

| T in 10⁻⁹ | L at m=1 | m=2 including the split | m=3 | m=4 |
|---:|---:|---:|---:|---:|
| 86 | 4 | 3 | 2 | 1 |
| 92 | 9 | 8 | 6 | 5 |
| 98 | 14 | 12 | 10 | 8 |
| 105 | 19 | 17 | 15 | 12 |
| 110 | 22 | 20 | 17 | 15 |
| 115 | 24 | 22 | 20 | 17 |

Then the joint probability of reaching X₄ under these conditions with E₄≥25,033,103 is **below exp(−92)**, apart from earlier errors outside the comparison. This includes all signed mask classes. No test is introduced at a prover or verifier. In particular, if using a moment restricted to U+Δ+229712 B≤U₀ one must still pay the corresponding complementary event.

## Integrating the target cells

Follow the two-factor split, Gaussian clipping and assembly of tworow.md with D=4·31², G=512·12152·85/4 and the signed rounding, K and first moment of [signedlag.md](signedlag.md). The free row may vary with the column. Columns are independent on the product grid when c and the exterior are fixed, and each covariance block and its trace depend only on having exactly one such donor.

At a regular point protect the same 64 columns for a full row as in tworow.md. For the split, protect the faces [0,64) in row 11 and [64,128) in row 10. Restrict at one Boolean axis below six. For a Boolean axis among 6,7,8 choose a whole aligned 64-face on the surviving side in [64,512) for row 10. In particular use [128,192) at axis 6 fixed to zero. For row 11 at a high axis with value one, bound that opening deterministically by 344960. Jensen gives M(4u)^(1/4)≥exp(115248u), so the extra cost is absorbed by 229712 B. In all cases the usable low-axis ratios are the same as in [tilted4.md](tilted4.md), up to a common nonzero multiplier that permutes the lane frequencies. The endpoint bound on those ratios depends only on the number of free axes and which axes survive, so no new exclusion is needed.

For a mixed design use the faces certified by [bridge.py](../universal/bridge.py). They all have the same six free axes 0,1,2,3,4,6. If the single Boolean coordinate is among these, keep each surviving half. Otherwise keep every surviving face and pay 229712 extra for each lost one by the preceding argument. Permuting axes 5 and 6 in the endpoint calculation of tilted4.md preserves its joint distribution. In particular the usable faces still depend on a common set of free axes, up to translations and nonzero dilations. The .10 charge there covers up to six rows. Fix the design before drawing this point.

Use Hölder on a set of n=64m columns containing all the protected positions. At exponent 4/3 keep the low factors on these n columns. At exponent 4 keep the opening factors. The latter use disjoint protected letters with all other columns held fixed, so the m grid prices multiply. The other 512−n columns can then be integrated at the original tilt. The uniform opening price also holds at additional, unused positions included to reach n by conditioning on those positions only in the opening branch.

## All prospective masks and first success

Let δ be the smallest nonzero signed-shift distance in signedlag.md across the m donor masks. Partition before first success as follows.

* Class 8 has δ≥7 and passes both [signed grid estimates](signgrid.md) at step and 4 step/3 with x=38 for each donor. Here step is the first entry of the schedule for the chosen T. The whole class is charged without using its probability.
* Class 7 has δ≥7 and fails at least one of these estimates. Its probability is ≤2m exp(−38). The script also allows the mass bound on δ≤7 in this class.
* Classes d=1,…,6 use δ=d and the signed-run bound of signedlag.md multiplied by m. They do not require the signed grid estimates.

At class 8 the same uniform per-column cost applies to each donor. At every other class use loglow at the applicable d and the two step values. The K and variance bounds use the minimum distance. Masks may be shared across columns because the comparison fixes them before integrating any donor digit. The script uses a separate u for each class and the same T on the whole earlier law. At grade probability ≤exp(−r) the scalar price is ≤exp(tL/T−r(1−t/T)) by Hölder, using s/1024<t≤T. The 40 first-success factor acts outside this calculation. There is no resampling of the support, signs or earlier witness.

In the script fixed contains the preceding charges except the earlier tilt allowance tL/T and products accounted for in ref. The latter uses powers 40,36 and 9m to clear the outer 9/10 and opening 1/4. A proposed lower bound on each negative log is verified by a rational upper exponential before using it. The eight upper probabilities plus the common endpoint exception sum to less than exp(−92).
