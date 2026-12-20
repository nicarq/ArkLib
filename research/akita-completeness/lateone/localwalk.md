# A local rank bound for a known missing equation

Use the original fixed-input law in [rankone.md](rankone.md). A projected pullback equation here is a necessary linear equation on the packed contributions of specified T1 products to one of the two large signs, obtained by [averaging on the product kernel](../deficient/cube_forward.md). Its support S consists of exactly those whole rows with a nonzero coefficient on a retained position. Let $L_S$ use all T0 labels meeting S, including the two cuts of each row in full.

## Smaller observation

Suppose that the equation and its translate are known from $z_S$, just the labels meeting S. It suffices to have a candidate at that observation that gives the necessary equation on the later event of interest. More generally allow a fixed larger label set A containing all those labels, then use $L_A$ throughout the smaller-observation argument. The first case uses $A$ equal to the labels meeting S.

**On both signs no member of S can be a coloop modulo $L_A$**, outside the sibling and one-pivot prices. Indeed integrate the fixed-character comparison on the full fiber given z and all products. Its absolute contribution on the event is bounded by the indicator of the necessary equation. For the hit test hold only the smaller observations, on which the rows of S and the candidate equation are specified. Discard later conditions including the correctness of the candidate there. If a member is free given all other members of S on a sign at this smaller observation, use the endpoint test or [the sibling test](../deficient/full_sign.md) with that law. When the whole interior varies on both signs at this smaller observation, take the half containing a nonzero coefficient. Use its sibling and the other terms as two groups. It is free given the sibling by whole-product uniformity, and free given the other terms by the assumed coloop on one sign. When only one sign varies, hold the other terms and use [the monomial test](../deficient/monomial_graph.md) on the sibling halves. The fixed component of the row at this observation is a nonzero scalar multiple of the sibling offset, whose marginal is taken under the still smaller row observation, including the [single-slot extension](../deficient/two_short.md#the-boundary-case-of-the-sibling-argument). Other terms translate the condition. For an endpoint, one free component makes the retained half uniform with all other terms held.

In particular let W on one sign, or its projection onto the tested rows, be fixed before z. For a support S on which W has a missing equation with exact support S, choose one such equation deterministically. Use it with $L_S$. The proof in [retained.md](retained.md#prices) pays separately for every support, so it can use the conclusion for all S at once. For a candidate requiring an auxiliary choice of A depending on later observations, one must account separately for the possible earlier tests.

## The homogeneous test

Let $l=|S|$. On either large sign, absence of a coloop implies that the space of relations modulo $L_A$ contains a vector with every coefficient nonzero. For each coefficient its vanishing cuts out a proper subspace, and the field has more than l elements. Hence, restricting to the physical 256 columns, a necessary relation is
$$
      \sum_{i\in S} c_i B_i + h=0,\qquad c_i\ne0,\quad h\in H,
      \qquad H=L_A|_{[0,256)}.
$$
H is fixed by the input. In the local case take the tested large sign also for the T0 label rank $r_S$ touching S, so $\dim H\le r_S$. Either sign can be used separately. Neither the existence of a relation nor any choice of coefficients is included in the conditioning of a slot test.

Refine the eleven-slot grids of S into strips of widths $w_0,\ldots,w_{n-1}$. Extend the grid through any fixed prefix with zero observation vectors. There are no coincident cuts among distinct rows. Sweep from left to right as in [circuits.md](circuits.md#a-relation-with-unknown-coefficients). Hold all opposite T0 components. In the first strip read all but at most one rank freely. If its l labels are independent, read $l-1$ first and charge the last. All later strips have one entering label. If that label is independent of those held previously, record a gain $g_j=1$ and charge $w_j$. Otherwise $g_j=0$. Rank increases and their order are determined by the root vectors. There are at most $l-1$ free ranks, so $r_S\le l-1+\sum_j g_j$.

For the charge maintain all homogeneous solutions in $(c,h)$ to the earlier columns. Normalize the entering coefficient to one in this space. If that chart is empty the relation is impossible. All other rows on these columns are held. The possible values of the incoming slots must fill their affine image space without any deficient equation, by [one-sign projection](../deficient/one_sign.md). Thus the incoming slots reduce the chart dimension by their number, and reduce the homogeneous dimension by the same amount provided a solution with all coefficients nonzero still remains. The chart can change at the next step. This proves the charge without enumerating coefficients.

## Consecutive gains

Add one to the total charge whenever all of the following hold.

* $j\ge1$ and $j+1<n$, so strip j starts at a true cut.
* $g_j=1$ and $g_{j+1}=0$.
* $w_j\in\{1,2,3,4\}$. If $w_j=3$ require $w_{j+1}\ge2$.

Only the first one or two columns of the next strip are used. These conditions allow the other rows to cut the usual long edge short. Since the arrival at strip $j+1$ occurs before the fresh label ends, it changes a different row. All rows in that strip except the two arrivals already have their values fixed there before the first of the two arrivals. Their contributions are translations once coefficients are chosen.

If strip $j+1$ cost no homogeneous dimension, all earlier solutions would satisfy its equations. Choose a deterministic solution with all coefficients nonzero just after imposing strip j. This choice now uses the labels held before strip j and only the first $w_j$ slots of the fresh label. Keep the opposite T0 components fixed. The chosen solution makes the next slot of the fresh label and slot zero of the next arriving label determine one another. The same is true one column later when needed. All other contributions are known translations. Applying [the short-entry test](../twolive/projective.md#one-more-unit-at-a-short-entry) for widths one through three, and [its width-four extension](threepair.md#one-further-price-for-a-short-edge), costs less than $2^{-137}$. These tests hold the indicated initial native groups of the fresh label before reading any other part of that label. The affine scalar marginal is used there without any later rank or chart-success conditions. For a known fixed value on the next entering row, use the small-rank case of the same tests with rank zero.

Thus the next strip must lose at least one dimension. Charged transitions $1\to0$ have no strip in common and charge only strips without an incoming rank gain. Write e for their number. At least one homogeneous dimension must survive. Consequently
$$
         \sum_j g_jw_j+e\le\dim H+l-1 .
$$
For $A=S$ in row notation, subtract $\sum_jg_j$ and use the free-rank bound. The integer test is
$$
              \sum_j g_j(w_j-1)+e\le2(l-1).
$$
Enumerate gain sequences by the previous bit and integer cost so far, retaining the largest number of gains at each state. The bound on $r_S$ is $l-1$ plus the maximum at the last step. This includes singletons. A full first strip of l independent labels may always be charged in the preceding order. A dependent first strip needs at most $l-1$ free ranks.

The same transition test is valid for a nonlocal circuit on selected columns with fixed offset dimension D. Use the total budget $D+l-1$ and each strip's price equal to the number of selected columns. For an extra charge require both strips wholly selected. The gains still refer to the full physical labels. The comparison prices and numbers of deterministic choices must be counted in each application.
