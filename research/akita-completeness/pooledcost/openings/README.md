# One remaining image block at full row ranks

Use the [original reached experiment](../../historymass/README.md#experiment), [73,231 proof bytes](../../refs/schedule-catalog.tsv#L94), one shared setup, the corrected radix, original stops and first successes and all 4,096 attempts. Let $H_3$ denote reaching L3 and exhausting the proposals. Assume both large ranks of M are 1,024. We allow arbitrary rank loss after deleting columns.

The [new opening comparison](opening.md) covers the 20 images of blocks 14 and 15. Together with the [270 other images](../residues/README.md) this leaves **only the ten positions of block 29**. [The subsequent comparison](../box/README.md) covers the last ten under the same full-rank premise. This does not settle the unrestricted 0.004 target.

## The remaining statistic

Let $b_0$ be the [class zero image tariff](../separate/prices.md#two-measured-quantities). The 80 plane energies of block 29 have the same class with multiplicity five. Write
$$
 R_{10}=\frac1{2560}\sum_{a=0}^9\sum_{j=0}^7
 (b_0(E_{29,a,j})-1.130349),\qquad B=\frac{19190611}{32000000}.
$$
For each indicated a in the next display, define $Z_a$ to be the reached integral of $\min(1,44(B+R_{10}-a)_+)$. It is not divided by the probability of reaching L2. The [supporting-line comparison](../bridge/comparison.md#one-supporting-line-for-the-full-sum) gives
$$
 \Pr[H_3]\le10^{-9}+\frac{200}{199}
 \left(\frac1{65536}+0.001060207+K_a+Z_a\right).
$$

| Center a | $K_a$ | Sufficient $Z_a$ | Threshold $a-B$ | Joint upper bound for $H_3$ and $R_{10}\le a-B$ |
|---:|---:|---:|---:|---:|
| .600 | .001848870 | .001055663 | .00029340625 | .002939032 |
| .620 | .002326028 | .000578505 | .02029340625 | .003418588 |
| .640 | .002873958 | .000030575 | .04029340625 | .003969272 |

Choose one row for the whole integral. The last column uses the original nonnegative upper bounds on the restricted event. In particular the .640 row gives a joint estimate whenever the **average tariff on the 80 planes is at most 2.419738**. Indeed the cutoff is $1.130349+32(.640-B)$. The reached probability of going above that cutoff would suffice as a bound on $Z_{.640}$. The subsequent proof prices all 300 images together and does not need a tail bound at this cutoff.

## Numerical certificate

Use [the same rescaling](../residues/README.md#adding-the-new-terms) with twenty more individual groups. All twenty are class three. The weight denominator becomes 729160826. For these images the first calculation includes the same $2^{-70}$ numerical allowance as for the response images. Keep this positive allowance. Also pay the full spectral norm times $2^{-107}$ per block-14 image and $2^{-92}$ per block-15 image, and cover each substitution failure by $2^{-680}$ on the clipped test. All three costs use the first-success factor. The [script](pricing.py) separately rounds up their sum. [The log](pricing.log) gives all schedules having a nonnegative remaining budget. The final column is evaluated at the reference, which also gives the stated joint estimates for unit share.

Lean checks [the two choices of bundles and the arithmetic of the remaining budget](../pool/modules/BundleChoice.lean). The lemmas on probability assume the displayed upper bound and the corresponding caps on the separate terms. They do not bound the ten images.

The main steps are the [bounded deletion argument](pivots.md), [retention of one evaluation](projection.md), [ten-factor multiplier](sums.md) and [averaging over the actual observations](opening.md). The argument for block 14 also covers a local deficit up to 55 with the smaller bias exponent 96. This does not extend the numerical table to deficient roots. These comparisons are written proofs with exact arithmetic checks. Run `bash pooledcost/check.sh --kernel` from the research directory to repeat the calculations and the separate Lean audits.
