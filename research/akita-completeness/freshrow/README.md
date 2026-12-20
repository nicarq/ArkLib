# Block 14 with dependent images

Use the [direct fp32 experiment](../historymass/README.md#experiment), an admitted root and query fixed independently of the shared setup. All probabilities count joint mass. The [73,231-byte schedule](../refs/schedule-catalog.tsv#L94) and the honest prover are unchanged.

The old upper bound of [68 parts per billion](../sharedtail/block14.md) required independent interior images and a cap on the rank exposed outside them. **The exposure cap can be dropped entirely.** Some dependencies inside the selected rows are also allowed. The figures below bound the probability of reaching L2 with the block-14 score at least 150,000. They do not measure L3 exhaustion.

| Sufficient condition, each on its own | Joint upper bound in parts per billion |
|---|---:|
| One opening row with 18 images left after the [two projections](argument.md#two-projections-of-the-relations) | 17 |
| One row with at most [two lost CRT dimensions](argument.md#two-lost-dimensions-with-arbitrary-support), in any positions | 17 |
| All 30 rows, at least 17 images left per row, every nonzero relation needs at least two rows | 17 |
| All 30 rows, at least 13 left per row, every nonzero relation needs at least 24 rows | 21 |
| Any 140 of the 671 interiors identify every relation, with 13 or 14 images left per row after two disjoint sets of 140 | 20 |
| A [free pair of setup positions](#an-active-opening-row) under a nonzero opening row | 17 |

The numbers are [rational upper bounds](bounds.log), conditional on the mathematical arguments and prior inputs. For example, the first test can handle two repeated pairs per row even if observing the 710 relevant images determines the entire T2 tape. The last test applies even with just one nonzero interior image. The [30-row calculation](argument.md#when-a-relation-needs-many-rows) uses no independence between rows. Coverage depends on the arrangement of the relations. A rank number by itself does not certify the table.

## What follows for every root

Use $R_2,F,W$ from [the original trial](../sharedtail/README.md#the-original-trial) and
$$
 Z=3\sum_{a=0}^9\sum_{d=0}^7(X_{ad}-4816),\qquad W_{150}=W-Z ,
$$
where $X_{ad}$ is the cell energy of the corresponding block-14 image and digit plane. Keep the negative score for a zero image. On the zero root $Z=-1155840$, so a small uniform two-sided tail would be false. Only the upper tail enters the miss estimate.

For an arbitrary root expose $T_0[0..709]$, the fresh point and the independent earlier coins in the [one-proposal experiment](../retained/argument.md#scope). This fixes the packed source $s$. Let $D_8$ be the event that $s\ne0$ and, on this fiber, some at most eight of the 1,280 scalar **output words** have a linear dependence in their varying parts. Equivalently a nonzero functional with at most eight scalar positions pulls back into the observed row space. This event uses the source and linear maps alone. It never reads the actual T2 outputs.

Write $\delta_8=\Pr[R_2,D_8]$. Every fixed input satisfies
$$
 \Pr[R_2,Z\ge150000]\le17\cdot10^{-9}+\delta_8,\qquad
 \Pr[R_2,F]\le43\cdot10^{-9}+\delta_8+\Pr[R_2,W_{150}\ge2347000].
$$
Indeed on $s=0$ the upper event is empty. Off $D_8$ with $s\ne0$, every set of at most eight scalar outputs is uniform on the raw fiber. Each term of the [degree-eight score test](argument.md#the-score-test) reads at most eight scalar outputs, even if it uses several digits of one word. Its conditional mean therefore equals the mean on the uniform field grid. [marginalMoment and sparseComparison](FreshRow.lean) derive this equality from equal product moments on the small projections. Apply the density comparison to the **whole nonnegative polynomial** on that grid. Restore first-passing selection only on the good part and keep the reached mass of $D_8$ as written. The [26 ppb bound](../sharedtail/score_tail.log) for the original trial with $W<2497000$ gives the second inequality by taking the union. No comparison assumes a fresh setup after selection.

For a row in the table replace the **whole** $17\cdot10^{-9}+\delta_8$ by the corresponding numerical bound. Thus the first row gives **43 ppb plus the residual score probability**. The table can work even when every active fiber fails the eight-word test. In particular the universal formula does not prove that $\delta_8$ is small.

## An active opening row

Take $r$ from 66 through 95. Require at least one whole interior $T_0$ image with a nonzero root row. Such a row contains a unit by [shortness](../retained/argument.md#scope), so the image is uniform on the raw tape and zero with probability $q^{-2048}$. On a nonzero image some opening table has a nonzero Boolean entry. Its multilinear extension is a nonzero polynomial of degree at most 12, so the chance over the point that this entire opening row vanishes is at most $12/Q$, where $Q=q^4$.

The 32 packed small entries of this opening row occupy big offsets $2(r-64)$ and $2(r-64)+1$ in each of ten T2 bands of length 64. Suppose arbitrary changes to these twenty big positions can be compensated by changes **outside** the first 640 big positions while keeping the 710 observations fixed. Equivalently their columns lie in the span of the tail columns in each CRT factor. This can be checked once, before setup. All other source slots may depend on the observations. Whenever the opening row is nonzero one of its short small entries is a unit. Varying its matching tape slot separately in each band gives all ten outputs, so the reference calculation applies. Adding $q^{-2048}+12/Q$ before transfer still rounds to 17 ppb. The choice of active opening row may differ by band. In that case use the same column condition for the ten chosen pairs and add $10(q^{-2048}+12/Q)$ before transfer.

## Where the proof stops

The [controls](controls.py) include the matrix $M[j]=e_{j\bmod300}$ for the 710 rows. Every single row of interiors is determined by images outside it, the full 671-image space has dimension at most 300 per factor, and the first four setup bands are fixed by the observations. Neither two disjoint projections of the full relation space nor the free-pair argument can work there. This is a limitation of these sufficient conditions. It gives no lower bound on the probability of honest failure. The code checks matrix geometry, without claiming a complete protocol execution for every example.

The open step is to exploit the actual signed digit sums when several occurrences share one underlying image. Counting each occurrence as an independent image would overstate the randomness. Even a uniform estimate on block 14 would leave the other terms of $W_{150}$ and later folds.

## Verification

Run `PYTHON=/path/to/python-with-numpy bash research/akita-completeness/freshrow/check.sh` from the ArkLib checkout with Lean 4.36.0 and its Mathlib packages. [Fourteen local lemmas and one reused lemma](axioms.log) check the finite comparisons. [The derivation](argument.md) supplies the character expansion, the packing argument and the connection to the sampler. [The controls](controls.log) include finite orthogonality, dependence among projections, the threshold for eight-word moments, and every dense dimension from 1 to 140. They are separate from ArkLib's production audit.
