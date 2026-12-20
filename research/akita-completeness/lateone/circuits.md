# Two surviving signs in a high band

Keep the fixed honest law of [rankone.md](rankone.md), before selection, with unchanged proof size. A high band misses the first 256 columns. We exclude post-target ranks $(1,1),(2,1),(3,1),(2,2)$, up to exchange, outside the earlier comparisons and the conditional tests below. The path argument permits an arbitrary field multiplier that can depend on the observed labels.

## A relation with unknown coefficients

On a chosen big sign suppose a set C of $l=2$ or 3 rows satisfies
$$
        \sum_{i\in C} c_i B_i+h=0,\qquad c_i\ne0,\qquad h\in H,
$$
on a specified set of columns, with H a fixed space of dimension at most D. We will use all 256 columns. Work with one T0 sign for measuring label ranks. Hold the opposite T0 components throughout. A label in the span of earlier held labels on the rank sign is now known. Treat fixed data and the grid before column address 16768 as known labels of rank zero. A repeated physical label has the same input vector at each occurrence.

Maintain the homogeneous solution space in the variables $(c,h)$ using the strips already read. Its initial dimension is at most $l+D$. A successful relation requires a vector with all coefficients nonzero at every step. Suppose a strip of w columns becomes known on reading one new independent label, affecting just one row i in that strip. Before reading it, intersect the current solution space with $c_i=1$. This affine space is nonempty if the relation is possible, and its dimension is the current homogeneous dimension less one. The possible new i slots belong to its image under the affine map given by the other known rows and h, restricted to the strip.

That image must be onto, outside the [one-sign exception](../deficient/one_sign.md). For a deficient image take one fixed annihilating equation with its known translation. The new slots are distinct positions of the independent label. The conditional uniform component gives cost below $2^{-137}$ for the equation, after dropping all later events. When the image is onto, imposing the new slots cuts the affine dimension by w. The homogeneous dimension also drops by w whenever a solution with nonzero i coefficient remains. The normalization can change at the next step since all the earlier equations remain homogeneous. Therefore the sum of charged widths cannot exceed
$$
                              D+l-1.                          \tag{1}
$$
These tests do not condition on a selected multiplier or take a union over its values.

## Physical strips

Refine the eleven-column grids of the participating rows into strips. Their residues differ by $3(i-j)$ modulo eleven up to sign. Write d for the smallest circular separation. Every strip except the first and last has width at least d. Consecutive strips change just one label. Let r be the rank of all labels touching C on the chosen T0 sign.

Start at the left. The first strip gives at most $l-1$ ranks free. If all l vectors are independent, read the first $l-1$ and charge the last. Thereafter charge each new rank on the strip where it enters. Consequently
$$
                  d(r-l+1)-2(d-1)\le D+l-1.               \tag{2}
$$
In particular $r\le l+1+\lfloor(D+l-1)/d\rfloor$. At any strip the new vector is independent of the earlier ones, so a repeated label cannot cause an unheld second occurrence on that strip. The true geometry of block 23 is covered by the same argument with its fixed prefix.

For a pair at distance three there is an extra test. Its strips form the edges of the path of [sequential.md](sequential.md), with one vertex per label occurrence on each row. The width-eight edges are disjoint. With N vertices and b such edges, the physical count gives $N-b\le26$. Select a maximal family of t width-eight edges whose $2t$ endpoint vectors are independent. The unselected edges among these b have endpoint rank at most one modulo the selected span. Counting the other $N-2b$ vertices gives
$$
                       r\le2t+(b-t)+(N-2b)\le t+26 .
$$
If $r>26$, read both labels of each selected edge, charging the second one by (1). Then grow the visited portions of the path to include every vertex. Every further rank costs at least three, except at the two possible end edges which cost at least one. Thus
$$
             D+1\ge8t+3(r-2t)-4\ge5r-56.                 \tag{3}
$$
Both the ordinary sweep and the matched-edge sweep use the original law, with the path choices determined by the fixed label vectors.

## Applying the relation

Let $p=\max_\sigma\dim L_\sigma$ and set $q_*=p-14$. For signatures other than $(1,1)$, the interiors span the post-target signs by [the endpoint test](../interiors/quotients.md#choose-the-contraction-first). On either sign the earlier sibling and endpoint comparisons give $\dim W_\sigma\ge8a+4U$ with $a=\max(f,g)\ge2$. Therefore the dimension of P outside K on that sign is at most $p-7a-3U\le q_*$. Write s for the post-target rank on the tested sign. Take H to be the restriction of L to the 256 low columns. Then $D=q_*-s$ is an upper bound on its dimension because s new directions survive outside K. A minimal dependence on the post-target sign supplies the required relation on these columns.

For a set of held rows containing a post-target basis, every further row has conditional cap $q_*$ on the labels avoiding the held set. The known space is H plus the basis rows on the low columns. An inactive row has cap $q_*-s$, and a row parallel to one held row has cap $q_*-s+1$. Use the one-sign test in the deterministic basis order starting with the held labels. With b held rows of T0 label rank r on a sign of rank p, the remaining $p-r$ independent labels contribute eleven slots each, except for at most 17 lost at the outer cuts. In particular, since one row meets at most 25 labels,
$$
                   11(p-25s)\le(9-s)q_*+17 .
$$
This gives $q_*\le46$ for s one and $q_*\le103$ for s two. We allow all nine rows in these upper bounds.

### A rank-one sign

This covers $(1,1)$, $(2,1)$ and $(3,1)$. For $(1,1)$ take a sign moving at least three interiors if possible and use [the earlier path test](paths.md#one-sign-suffices). Otherwise [the one-sign comparison](../interiors/quotients.md#nonmonomial-triples-on-one-sign) leaves two interiors and both endpoints moving on each sign. Identical interior sets give [the two-interior estimate](../interiors/two.md). For different sets we can again use $q_*=p-14$. This was shown above at $a\ge2$. If $a=1$, every active interior on a sign still moves there after K. An interior active only on one sign and one active on the other sign project fully as a pair on both signs. Indeed take the first alone and use the sibling test on the second, which is free given the first. Both supported intersections therefore have dimension at least $16+4U$, including the endpoint-only dimensions. Hence $p+1+U-16-4U\le p-14$.

The argument now uses just one sign. The [line comparisons](../interiors/quotients.md) require at least three moving products on that sign. Among them are two at distance at least two, including endpoints if needed. They form a circuit. Equation (2) gives $r\le3+\lfloor q_*/2\rfloor$ whereas $11(p-r)\le7q_*+17$. These contradict $p=q_*+14$ for $1\le q_*\le46$.

### A rank-two sign

Group its moving rows by projective class. A triple from distinct classes is a circuit and spans this rank. If its residues have minimum distance at least two, (2) gives $r\le4+\lfloor q_*/2\rfloor$ whereas $11(p-r)\le6q_*+17$. This fails throughout $2\le q_*\le103$.

Seven or more classes always give such a triple. Among any seven representatives one can pick three nonadjacent residues by deleting at most three residues per choice. With at most six classes a singleton has the test of [starting.md](../interiors/starting.md) using at most five other class groups. If there are at least three classes, take two rows from each of three classes. The residue check leaves just five assignments with no separated representatives. None permits another moving row, and all include both endpoints. A size-two class containing an endpoint now has exactly the two other classes as groups, each leaving it free on this sign. Apply the two-row endpoint comparison of [starting.md](../interiors/starting.md#a-two-row-class-containing-an-endpoint) with those two groups.

There remain two independent classes. Each may move alone, so by the line comparison each contains at least three interiors or two interiors and both endpoints. Either choice contains two rows at distance at least three. Select such a pair from each class. For each pair (2) uses $D+1=q_*-1$. At distance at least four its T0 rank is at most $3+\lfloor(q_*-3)/4\rfloor$. At distance three combine (2) and (3) to bound the rank by
$$
 \min\big(3+\lfloor(q_*-3)/3\rfloor,\ \max(26,\lfloor(q_*+55)/5\rfloor)\big).
$$
Call the larger of the two distance bounds R. The union of the two pairs has rank at most $2R$. Every other row has cap $q_*-1$ because each is stationary or parallel to a held row. Thus $11(p-2R)\le5(q_*-1)+17$. This fails throughout the range.

## Checks and price

Run `circuits.py` and `circuit_control.py` with `rankone.py` alongside. The first checks the 216 pair and 504 triple paths and the integer inequalities. The control reconstructs all 256 slots directly, enumerates the class partitions including inactive rows, and checks the normalized projection step for linear systems over the field of three elements. It checks the rank cost again by allowing each possible number of short-edge gains.

Allow six blocks, six high bands, 512 masks, four sign pairs, 512 choices each for the rows and held set, 128 stages and ten orders or space types. This covers the two deterministic walks, the conditional basis orders and the available known spaces. There are fewer than $2^{45}$ one-sign tests, costing less than $2^{-91}$ after the $251/250$ transfer. Earlier sibling, endpoint, line and class comparisons retain their own prices. All claims concern a single honest proposal before selection.
