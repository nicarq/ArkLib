# The joint calculation over setup, response and endpoint

[Claim and scope](argument.md) · [Outward evaluation](pricing.py) · [Direct envelope](universal.py) · [Decimal cross-check](reprice.py)

## One map for all the images

Use [the smaller observation tree](../images/rank.md#smaller-observation-tree) including the prefix through S2, the direct openings and **every** A2 product. Its setup fibers are affine because each new measurement is affine at a fixed earlier leaf. Use the [B2 translation](../placement/argument.md#observation-order) on good fibers. This preserves the leaf, S3 with its actual suffix and all 96 A3 images in the joint law, replacing the raw B2 pair by an independent uniform pair. Discard the good indicator after the substitution in a nonnegative integral and pay the original exceptional mass once. Do this before fixing the A3 taps or using any image rank. Keep fresh ideal coins for the endpoint and attempts.

At fixed leaf and replacement pair, S3 is fixed. Let $H$ be the matrix of all earlier measurements with their translations removed and $G$ the map from setup to all scalar coordinates of $A_3S_3^\top$. Use the actual scalar order and weights in the [digit comparison](../nine/arithmetic.md#centering-and-caps). Select a basis of output functionals restricted to $\ker H$ in order of decreasing weight, breaking ties by index. The complement is $J$. If $G_2$ consists of the weight-two rows, define
$$
 r(M)=\operatorname{rank}\begin{pmatrix}H\\M\end{pmatrix}-\operatorname{rank}(H).
$$
The total weight omitted is exactly
$$
 D=(12288-r(G))+(9216-r(G_2)).
$$
Indeed the algorithm takes $r(G_2)$ heavy outputs before filling out the basis to $r(G)$. A deficiency of at most ten in total rank implies $D\le20$ regardless of weight. The formula gives a measurement procedure. We have not established either rank on random honest leaves.

This basis and the actual omitted outputs are functions of preserved data. Let $T$ be the total of all 96 image energies, and $B$ the positive part of the omitted centered sum from [the statement](argument.md). Pointwise $T-96\cdot115248-B$ is bounded by the sum of the kept centered costs. The kept outputs are jointly uniform on their full grid under the affine fiber law. The omitted outputs need no distributional hypothesis. At every positive tilt $t$ the moment is thus at most the centered grid majorant $M_{96}(t)$ from [the earlier arithmetic](../nine/arithmetic.md#centering-and-caps). Unused scalar factors are at least one by Jensen. This proves the bound for the corrected score on **all** leaves of the comparison.

In the exhaustion integral first use the [pointwise retry envelope](retries.md) and the inequality $.000989W+B\le b$. Upper bound the integrand with the corrected score, then drop the class indicator. Only now integrate the selected image outputs. The remaining terms involve S3, retained earlier values and ideal coins. Return to their marginal with the auxiliary B2 pair. We impose no restriction on rank when the other integrations vary setup. Earlier tests and comparisons on the marginal can then use their original larger tree. No extra weight for an image comparison is needed.

## Two independent triples per tile

Rows 0, 3, 4 and 5 have 64 aligned tiles of eight columns each. Each tile contains **two** complete Z2 triples. The [address check](faces.py) finds 512 distinct such triples. Apply the [odd-slot reduction](../row4/rank.md#joint-rank-on-odd-slots), then the [five-source T1 digit comparison](../row4/concentration.md#keeping-five-sources-per-position) using those two triples per tile. Hold unused digit strings fixed. All chosen triples are independent in this comparison at fixed translations. This does not separate the three digits of a triple.

For any pair of lanes, the value of its low vertex has maximum atom at most $2^{-24}$ and every nonzero $K$-linear projection has maximum atom at most $2^{-12}$. These bounds follow from eight independent even shifts in the two lanes, or four pivots in one lane. A difference of two independent samples has the same upper bounds. Consider two independent sample differences $V_1,V_2$ of the whole tile as vector-valued multilinear polynomials on three low axes. Each evaluates at the two Boolean low vertices to the corresponding independent low differences.

Suppose some direction at the actual bottom point has collision probability at least $2^{-22}$. The first difference lies in its kernel there and is nonzero at **both** low vertices with probability at least $2^{-22}-2\cdot2^{-24}$. Fix such a first difference. For the second to be collinear at both Boolean vertices costs at most $2^{-12}2^{-12}$ by independence at the two vertices. Hence the probability of the second lying in the actual kernel with noncollinearity at one or both vertices is at least $2^{-22}-2^{-24}$. On that event their determinant is a nonzero polynomial of degree at most six vanishing at the actual point. Average over samples first as in the [one-triple argument](../zrows/partials.md#a-bound-uniform-over-directions). No union over directions is needed. The bottom failure mass for all tiles and pairs together is at most
$$
 p_{22}=\frac{64^2\cdot6}{Q(2^{-22}-2\cdot2^{-24})(2^{-22}-2^{-24})}<2^{-67}.
$$
This argument concerns a law defined at fixed translations. On the original tape subtract the chosen five contributions for both triples to obtain those translations. They are determined by S2 and L2 coins and preserved by the earlier integrations. At the comparison stage only the selected independent digit inputs are varied. On failure, the original one-vertex determinant estimate still applies to that law. The carry estimate applies by conditioning on the other triple and using the uniform atom bound on the first, so it also bounds the mixture.

## Partition and costs

Use the [regular endpoint classes and scalar exceptions](../row4/argument.md#integration-order-and-costs). For the four partials, split each regular class before choosing a tilt. Use the following lower bounds $a$ on collision bits and upper bounds $2^{-v}$ on the corresponding masses.

| Bottom and support case | $a$ | $v$ |
|---|---:|---:|
| Two-vertex test passes | 22 | 0 |
| Fails, one-vertex test passes | 11 | 67 |
| Both fail, four isolated offsets in both sets | 7 | 89 |
| Both fail, minimum three | 5 | 126 |
| Both fail, minimum two | 3 | 142 |

For the last three, use the earlier $2^{-89}$ bound uniform at fixed coins and translations and the [offset counts](../row4/concentration.md#pricing-the-bottom-failures). Fewer than two with both failures is already paid by the old exception. If the regular class has allowance $2^{-e_0}$, use $m=2^{-\max(e_0,v)}$. The [four-row moment recursion](../row4/concentration.md#a-smaller-moment-when-the-score-is-small) uses mass $m$ and scale $2^{-v}$, six upper axes and the indicated $a$. On the particular regular branch numbered 8 the row-8 scalar test fails and has marginal mass at most $2^{-154}$. For the fixed reference law, this scalar test depends only on the fresh endpoint. The earlier supports have missing-offset mass at most $2^{-53}$. Their intersection before selection costs $1.009\cdot2^{-207}<2^{-206}$ and the $a=3$ branch there can be dropped. This does not multiply dependent endpoint tests.

For one lost coordinate use disjoint cases with mass allowances per specified face, then sum. Regularity of all the other axes is retained for the mixing estimates. Cases with two losses are already charged.

| Case number | Specified faces | Treatment of rows 0, 3, 4, 5 | Further usable side partials besides row 9 | Rows 1 and 2 |
|---:|---|---|---|---|
| 6 | Axis 4 through 7 either value, or 8 fixed to 1, total $9/Q$ | Two triples per active tile, five upper axes. Pay $9p_{22}/Q$ directly | Two surviving strong | Both |
| 10 | Axis 8 fixed to 0, $1/Q$ | Earlier lost-axis bound | Two strong and the row-11 half bound | Row 1 only |
| 11 | Axes 0 through 3 either value, $8/Q$ | Earlier lost-axis bound | Three strong | Both |

For the last row, all three pairs of faces in rows 6, 7, 10 retain three low axes and one high dilation. Pay for the extra four-round failure in the [surviving-side argument](../seven/energy.md#partials). In case 10 the row-11 direct faces 5, 6, 7 and 8 all have highest bit zero. Its factor is one, and the [four-face calculation](../nine/argument.md#mixing-the-direct-bits-at-one-common-endpoint) for the other eight axes still works because it uses relative factors. Use four fresh bits per lane as in [the improved score](../row4/concentration.md#two-further-savings). Allow chi-square at most $1/16$, costing $16S_{11}$ in the face law. This gives the factor $(17/16)^8M_1(4s)^{1/4}+2^{-500} e^{2s\cdot114912}$ including the old half comparison error. No scalar test using a random ninth multiplier is invoked here.

Use [the new face spans](faces.md) for rows 1 and 2 and [the earlier spans](../coupling/rows.md) for regular endpoints. When used, combine these rows with equal Hölder weights and the [single-partial moment](../coupling/partial.py). Both rows may use the very same endpoint. Apply Hölder to their combined term and the other four partials on the remaining marginal. In case 10 one row has deterministic excess at most 229,712. In lower-mass regular classes the calculation caps both. The [code](pricing.py) gives the weights. The loss of one axis is priced outside the moment, so the remaining eight-axis integral has mass allowance one.

## Combining the moments

For each of the 47 remaining endpoint and support cases classify the L3 mask by the [19-band test](../trio/argument.md#a-common-challenge-band), separately at the chosen tilt for that case. The actual case is determined before the candidate. Its band bound is uniform at fixed earlier labels. At the two-plane stage, the side comparison has weight .92 and the four row-9 comparisons have .02 each. Each reserves one of four disjoint 128-column faces. Consequently each position has total available weight .98. Use a single response tilt $t/.98$ throughout. No A3 taps are retained. The [row-9 comparison](../trio/argument.md#allocating-the-positions) and the later [side integrations](../seven/energy.md#which-quantities-stay-fixed) give the corresponding position and side factors. The six Z2-fed partials remain fixed during these comparisons. The [prior compensation argument](../rawjoint/joint.md#integrating-the-two-planes-alongside-ten-rows) uses $\alpha,\beta$ at that single response tilt, costs the same mean exception and has slope at most .000989 on every line. If the per-position bound is $g$, the response factor is $g^{512\cdot .98}$.

Specifically let $X=U+H+\sum_i(T_i+P_i)-B-.000989W$, excluding the binary suffix. The L4 input energy obeys $E\le X+b+49152$ on the specified class. For $t$ in the [allowed range](retries.md), its joint candidate contribution is bounded using $e^{t(X-\ell)}$ where $\ell=24980000-b-49152$. Write $C$ for the moment factor returned by [components](pricing.py), $c$ for its constant shift and $m'$ for the mask-band allowance. After the comparisons the charge is at most
$$
 4096\cdot1.009\,m m'\min\{1,C e^{t(c-\ell)}\}.
$$
The cap at one uses the original event mass bound. The factor 1.009 covers the [earlier accepted draws](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). The union over 4,096 proposals is at L3. The separate 4,096 retries at L4 are already in the exponential envelope. No independence between the acceptance event and the raw energy is used.

The pre-candidate charge in [pricing.py](pricing.py) keeps the old setup, endpoint, mean and span allowances, including their conservative transfer factors. It adds the row-8 intersection above, the third side test, the extra bottom test on nine faces, the new face spans and the extra row-11 test. Their sum with the old terms is less than $2^{-178}$. The exact ideal sampler permits direct uniform-tape integration in each remaining class. The arithmetic is rounded outwards. The [cross-check](reprice.py) recalculates both moment tables and their 1.1 billion totals in decimal arithmetic.
