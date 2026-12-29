# A joint raw comparison from local ranks

This concerns the [original](../Challenge.lean) setup, fixed input, arbitrary ordinary query and one fixed returned root proposal. Consider any residue a modulo eight. Take any five consecutive indices in the progression t≡a in [65,109), numbering from zero. The following are sufficient conditions for comparing several actual **T₁ products together**, retaining any fixed linear observations F of the setup with at most f big equations per sign. Their coefficients must be specified before the setup. For example one can retain early T₁ products, even if dependent. The general test below also permits more observations when their restrictions have smaller rank.

| f | Five halves 01234 | Full 02 | Full 13 | Full 024 | Full 012 | Full 0124 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 15 | 4 | 4 | 7 | 9 | 14 |
| 1 | 16 | 5 | 5 | 7 | 10 | 16 |
| 2 | 17 | 5 | 5 | 8 | 11 | 18 |
| 4 | 19 | 6 | 6 | 9 | 13 | 19 |
| 6 | 21 | 6 | 6 | 10 | 15 | 21 |
| 8 | 23 | 7 | 7 | 11 | 17 | 22 |

For each selected t take the native packets touching row t of X₁. Require their native rows on the **entire** setup to have rank at least the table entry on both big signs, separately for each t. The packets of different rows may be dependent. In the first column take the first or second 1024 scalar words of each selected T₁ reading, with the choice fixed per row. The other columns take all 2048 words. To use a threshold above twelve, omit row 65 by choosing the last five. Only twelve packets touch this row.

The joint law with F differs from the original law of F times independent uniform field words by <2⁻¹⁶⁰ in absolute expectation on tests bounded by one. This is before stopping indicators. By [common_marginals](../Marginals.lean) remove the same mass per comparison to obtain simultaneous upper comparisons on nonnegative tests of each listed marginal. Thereafter one may impose reaching, with only the upper comparison surviving. To replace field words by independent 32-bit grids multiply by (2³²/q) per word. The proof keeps F, but does not keep unused X₂ entries unless separately justified.

## Varying the free coordinate

Use [AxisAverage.joint](../AxisAverage.lean). For μ the original joint law write ν for the independent comparison above. Use one averaging projection per requested product or half. It resamples that coordinate uniformly, keeping F and all other coordinates. These projections commute, are idempotent and contract the supremum norm. The laws agree on functions of F alone and ν is invariant under each resampling.

For each nonempty subset H of the requested indices it suffices to compare the marginal on H and F to a mixture of measures each invariant under one of the H projections. **The free index need not be fixed.** Group the good fibers by any free index, obtaining the sublaws wᵢ in FreeOnSubsets. If the omitted mass for each H is at most ε the bound is 3^k ε for k requested indices.

Indeed expand each coordinate by its average and its centered difference. Each term depends only on F and its centered subset H, and every projection in H annihilates it. Thus its integral against every good sublaw of that marginal vanishes, as does its ν integral. Each centering costs at most two in supremum norm. The sum of these norm costs is 3^k. This argument permits a different set of setup observations for each H.

## Observing just the touched packets

Fix H. Let G(E) be the union of packets touched by indices in E⊆H. At row t and column c<256 the packet is floor((256t+c−16768)/11) when 256t+c≥16768, by [the stock layout](marginal.md). All remaining slots are fixed. Let Qₛ(E) be the native rank of G(E) on sign s. Observe T=T₀[G(H)] and F. The R rows of X₁ indexed by H are now fixed. For each sign s let Wₛ be a row basis of the annihilator of the attainable setup increments in positions [0,256) at fixed T and F. The basis is fixed before the observations. Its rank wₛ is at most Qₛ(H)+f. The conditional law is uniform on an affine space.

On sign s let Eₛ consist of rows whose coordinate axes are absent from the image of R on ker Wₛ. On a row outside both sets a full product is uniform conditionally on all the other products in H. For a half-product it suffices to be outside **one** set, since a free pure sign varies either half bijectively as in [smallrank](smallrank.md). Thus for failure in the full case E₊ and E₋ cover H. For failure in the half case both equal H.

For E=Eₛ nonempty stack Wₛ with the rows R[E] to form S. Its column span contains no unit axis in the R part. Indeed any axis in the projection to E lifts to one in H by correcting its other entries with the free axes of the removed rows. In particular rank S≤wₛ+|E|−1.

## How many columns must add rank

Scan columns 0 to 255 or in reverse on the rows in E. At the first position give all packets weight zero. Each later step starts at most one previously unseen packet, since the row boundaries have distinct offsets modulo eleven. The packets in different rows are disjoint. Give a new packet weight equal to the number of positions starting at its arrival and ending just before the next new packet, clipped at the end of its own interval and the end of the scan.

Fix either native sign u. At each start check whether this packet increases the rank on u relative to all earlier packets in the scan. Define Cᵤ(E) as the larger of the two sums of weights at rank increases. Then on the no-axis event above, outside the exclusions below,

    rank S ≥ Cᵤ(E).

To prove this, consider each position charged to a rank increase at packet g in row t. Suppose that the column lies in the span of its predecessors. Delete row t. In this smaller matrix select any coefficients expressing the column by its predecessors, abstaining if impossible. The smaller matrix up to this column is determined by the fixed inputs and the native readings preceding g, since no further new packet has entered. These same coefficients must work in row t, as a nonzero discrepancy would give its forbidden unit axis. This prescribes a nontrivial linear combination of the slots of g on sign s. The coefficient of the current slot is one. All coefficients and the prediction are functions only of the preceding readings. [The adaptive prediction estimate](shiftcalc.md) bounds this by 2⁻¹⁸⁷ on the original prior. In particular the test does not condition on being in the no-axis case.

Use both directions and both signs s,u for every nonempty E⊆H. The excluded mass is at most 8·256·(2^|H|−1)·2⁻¹⁸⁷. In particular 3⁶ times the largest of these costs is below 2⁻¹⁶⁰. There is no extra union over H because it is included by the centering argument. The assumption that packets do not occur in different rows is used before invoking the prediction estimate.

## General test and arithmetic

For every nonempty H and every candidate cover (E₊,E₋) above, require on at least one sign s with Eₛ nonempty and some u

    Cᵤ(Eₛ) > wₛ + |Eₛ| − 1.

This suffices by the two rank bounds. It works for up to six readings in the progression.

To obtain the table choose u maximizing Qᵤ(H), and let q₀=Qᵤ(H). For a subset E and proposed rank r, bound Cᵤ(E) below by c(E,r), the larger of the sums of the r smallest weights in the two scans. The first arrivals at the starting column have weight zero. If the test fails then on each proposed nonempty E we have

    c(E,Qᵤ(E)) ≤ q₀ + f + |E| − 1.

In the half case use E=H. For the full case bound Qᵤ(E) above by the largest r≤q₀ satisfying this display, taking zero for the empty set. Write a,b for the two resulting bounds. Discard a case if E=H has upper bound below q₀ or if a+b<q₀. By submodularity the intersection has rank at most a+b−q₀. Thus a common lower bound on the rank at each row cannot exceed the least of the bounds on the nonempty sets and their intersection when nonempty. [gapgrid.py](gapgrid.py) maximizes these obstructions over all H, q₀, covers and five-row lists, then adds one. The computation uses no assumption of independence between two packet rows.

## Two examples with the whole prefix exposed

Take b=15 or b=17. At native rows j<256 use the coordinate row eⱼ. At the remaining rows use the length-2560 all-ones row plus e_{j mod b}. Each entry is a constant polynomial. These are valid coefficient tables. In [Stock.native](../StockSource.lean) use the integer Σ dᵢ128ⁱ in each group of five scalar positions with desired digits dᵢ∈{0,1,2}. It fits the positive centered range.

Both native ranks are 257 and T₀ determines the entire prefix [0,256). On any packet list arising here let A index the distinct coordinate rows and B the distinct added coordinates among all-ones rows. The rank on either sign is |A∪B|+1{A∩B≠∅}. Indeed the all-ones direction has a coordinate outside A∪B and can be separated from the coordinates when an index occurs in both lists. Otherwise each index has its own pivot.

Use this rank formula at every start of each scan. Across the eight cohorts the packet ranks of the full lists of five or six readings range from 39 to 64 for b=15 and from 41 to 66 for b=17. Minimizing over all subsets and covers gives respective margins of 10 and 25 **before** deducting f, using Qₛ(H) in place of wₛ. We may therefore retain all early products of the same cohort, at most nine, with their actual joint law. All five or six late readings in that cohort have the joint comparison above. Nothing here asserts it simultaneously across the different cohorts, nor conditional on all of T₀.
