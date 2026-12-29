# The fifth stage from six column intervals

**Which hypothesis does this eliminate?** On the input test below it eliminates all four earlier T₂ distribution hypotheses of [the separate comparisons](separate4.md) from the fifth field of [TierEstimates](../TierBudget.lean). No probability bound on failure of a property of the input is taken. On an input that fails the test the earlier comparisons or a different estimate are still needed. The later tests F₃, B₃, V₃ and d₄=0 remain, with exactly the same meaning and observation order. Thus the fifth field is still open for [the unrestricted theorem](../unrestricted.md).

Let each of these half-open intervals of **native** columns have some nonzero entry in at least one of the 1024 rows. The row may be different for each interval.

    [171,554)   [512,896)   [854,1237)   [1536,1920)   [1878,2261)   [2219,2560)

Use [Stock.native](../StockSource.lean), in which each of the 512 original columns has five big digit columns. There is no restriction on the rank, overlap or repetition of the rows. For each such input and every query fixed before setup in [the same experiment](../Challenge.lean), the following estimate holds. Write G for the four remaining tests above on their reached records.

    E[1{reach X₅, p₃≥1/40, p₄≥1/200, G} (1−p₅)⁴⁰⁹⁶] < .948 · 2⁻¹³³.

The floor on p₃ is part of the fifth field already. This written estimate uses [columns5.py](columns5.py), the native cases in [separate4.py](separate4.py) and [lastcells.py](lastcells.py), and their earlier checks. No mask, observation or bit of the proof changes.

## The marginal laws available on these inputs

Use the indexing of [the seven groups](../universal/grouped.md). For a=16,17,18,20,21,22 in order let x=4+8(a−16). The row X₂[a] uses half a T₁ product, seven entire products and half another, from source rows x through x+8. Indeed 1024a=15808+128x+64 in small cells. Call it active if one of those X₁ rows is nonzero. Each interval in the display keeps all six response slots of each of its columns c in [256x,256(x+9)), since they are 6c through 6c+5. On root passage any nonzero response at that c therefore ensures activity. Fix a nonzero native entry there. With all other masks fixed, zero response determines the row mask uniquely by [integer injectivity](../terminal/nonempty4.md). The [early admission estimate](../../carry/argument.md) gives p₀>.99. The total mass on arrival with missed activity in at least one of the six rows is at most

    M = 600/(99 · 2¹²⁸).

This mass is too large to throw away. We price it separately below.

Condition on the root table with all six active and on the L1 point. Consider any of the lists of products Y(a,b) below. Among the six active rows take at most one product per band b and use at most one raw row on b<4. Additionally take at most one nonzero opening row a=12 or 13 per band. These lists have the same comparison as a group in [the seven groups](../universal/grouped.md). To see it, integrate the bands b≥4 conditionally on the setup prefix. For an active multiplier from an observation of dimension D≥1024, failure of the two products to be onto on either sign costs at most 2p^(64−D) on the original prefix law. Drop these good-event indicators after comparison. For the low bands condition just on the one raw observation and the fixed opening products there. The cost of a rank failure is at most 8p⁶⁴(33²)^(D+128)p^(−D) by the same pivot count. On success integrate the raw outputs and then use the uniform fixed opening law. Earlier L1 and L2 stopping indicators can be dropped since the listed multipliers are determined by the root, the L1 point and the indicated setup readings. The union of exceptions on these lists costs less than 2⁻¹⁷⁰⁰⁰. One can remove this event before the earlier Fourier calculation, with the final cost on the original law. There is no comparison keeping all the lists at once.

For the two uses of X₂[12], X₂[13] we also need to bound their structural zeros. Each row consists of 32 consecutive L1 openings of rows of X₁, starting at row 0 or 32 respectively. Activity at 16 and 22 ensures a nonzero X₁ row within each block. The L1 opening of that row is a nonzero multilinear polynomial in twelve independent K coordinates. A Boolean choice in [openingEarly](../StockSource.lean) selects a column and a position within the stride, giving a nonzero word. Thus each zero-row event has probability at most 12/Q over the L1 point, Q=p⁴. The small charge below for this event also includes a mask test.

## Differences on one or two rows

Use the observation order and both positive charges of [separate4](separate4.md#observation-order). In the remaining expectation at X₄ keep p₃≥1/40. For a positive exceptional event at a passing response use first-success price 40. Fix all other masks and use d independent prospective draws of the indicated mask rows on the **same** record. If the conditional probability of the event is a and each successive exclusion costs at most δ, all d events and exclusions together have probability at least (a−δ)₊ᵈ. Take Jensen over the record. At u₀=32/33, subtracting recombinations from different draws cancels every cell outside the changed mask rows. The necessary conditions now use only the listed products and the masks. Drop passage and use the upper comparison on the lists, with independent radix-16 digits on [−8,7]. There are at most twelve products in any one list. The multiplier including selection and the density (2³²/p)^(12·128) can be taken as J=40.01 **outside** the root. There is no such multiplier on a zero Fourier term.

Vertex j=8t+i in row r uses Y(a,b) with 10a+b=64s+16r+t−414 in mask row s. Use every i from 0 through 7. Here are the choices, with separate options in row zero. All ranges include their endpoints.

| r | One mask s=9, values of t | Two masks, s=9 and | Common t for two masks |
|---|---|---|---|
| 0 | 0…7 or 8…15 or {2,3,10,11} | 10 | 0…3 |
| 1 | 2…11 | 8 | 6…11 |
| 2 | 6…15 | 8 | 6…9 |
| 3 | 0…9 | 8 | 14…15 |

The first option in each row supplies at least 64 vertices. For each split or Boolean face use the best one-mask option independently. Only the two-mask tests on rows 1 and 2 use opening rows 12 and 13 respectively. All these choices satisfy the list rules above.

## A count for repeated draws

For a fixed nonzero K-linear form H on the 32 logical lanes, its four scalar outputs on a packed response have a four-dimensional dual space W on the degree-128 ring. Use the constant coefficient of the negacyclic product as the nondegenerate pairing, so multiplying the input by a mask multiplies the dual by the same mask. Pre-packing of a donor cell is an invertible change of variables. For l changed masks the four directions of a difference are the vectors w(Δ₁,…,Δₗ) with w in W. Here Δ is measured from the first draw. With b previous differences the probability that these four new directions fail to add four dimensions is at most

    D(l,b) = 2 binom(64l+3,3) · 9^(4b+3) / Lˡ,     L=2¹²⁹.

Indeed pick a sign on which a witnessing w is nonzero. In its field of degree 64 let the projected space have dimension e≤4, and put N=64l. The vector a of new masks in the projected space of N scalar entries has only nine choices per entry and determines all masks by shortness. For base masks c it must satisfy w(a−c)∈V for a fixed space V of dimension at most 4b. This includes the possibility of zero product.

Here is the dimension count, over an algebraic closure only for the estimate. Omit a sign with e=0. In the Segre embedding of projective spaces of dimensions e−1 and N, use coordinates w and (a₀,a). Its degree is binom(N+e−1,e−1) by the Hilbert function in [rich](../universal/rich.md#counting-the-arrays-without-enumerating-the-functionals). The equations w(a−a₀c)∈V are linear sections of that embedding. Keep the open part where a₀≠0 and multiplication by w is invertible, which contains all relevant points over the prime field. Over each such w the fiber has dimension at most 4b. Hence components meeting that open part have dimension at most 4b+e−1 and their degrees still sum to at most the original degree. This follows by successive proper hyperplane sections as in rich, retaining a contained component unchanged. Choose a linear form λ in w nonzero on all of the finitely many relevant witnesses, possible over the infinite closure. On λ≠0 slice a nonconstant coordinate aᵢ/a₀ at each of its nine allowed values v by the hyperplane λ(w)(aᵢ−va₀)=0. Each slice decreases dimension on that component, with sum of degrees at most its degree. When every coordinate is constant there is just one possible output. This counts at most binom(N+3,3)9^(4b+3) outputs per sign, proving the bound.

For a projection to one whole pair of lanes, there are eight prime directions. On either sign their projection has dimension four since the sites are four consecutive powers and their translates by 64. Apply the same count with previous dimension at most four per difference on that sign. The checker uses twice D(1,1) for this case.

## Rank from a single source cell

We need a K-span estimate even when two mask differences read exactly the same prime cell. For the first difference require a nonzero mask difference. It is a unit on both signs by shortness. In each sign field D of degree 64, put E₀=𝔽ₚ[X⁴], of degree 16 because p has order 16 modulo 64. Require the ratio B of the second difference to the first to be outside E₀ on both signs. For fixed first difference the forbidden new mask lies on a translate of a space of dimension 16 on a sign. Its values on 16 pivots determine the whole mask, giving exclusion at most 2·9¹⁶/L. This covers also the initial exclusion 1/L per draw.

As x ranges over the prime ring, take x and Bx, packing each as 32 logical K lanes of four consecutive prime entries. Their **joint K-linear span** is K⁶⁴. To prove this put Y=X⁴ and write the prime ring as four components over S=𝔽ₚ[Y]/(Y³²+1), in the basis 1,X,X²,X³. The lane map is the same fixed nonzero row τ of the four K basis elements on each index of the four components. Write M for the 4 by 4 matrix of multiplication by B over S. If a K-linear functional on the two outputs vanishes identically, represent its two arrays of 32 K weights by A,C in K[Y]/(Y³²+1) using the constant-coefficient pairing. Testing each prime monomial separately gives

    A τ + C τ M = 0.

In every field component over K, Y is a primitive 64th root, and that field has size p¹⁶ since K has degree four. The image of S there selects one of the two signs. The matrix M there represents multiplication by the corresponding B in the degree-four field extension of that component. Indeed adjoining X with X⁴=Y has degree four by the order of p modulo 256. Such multiplication has no eigenvalue in the component, since B minus any scalar there is a unit. Thus A and C vanish on every component and the claimed span follows. Projection to any m lane pairs in each of the two outputs still spans K^(4m). Input packing and the first mask difference are prime invertible so this applies to the two stacked differences of one donor. A prime basis for the image modulo an affine K constraint of codimension h spans the corresponding K quotient, hence at least h scalar pivots are available. On the independent digit grid the cost of hitting that affine space is at most 16^(−h).

For each **specified** set of m pairs require affine rank at u₀ at least nₘ,

    m    1  2  3  4  5  6  7  8   9  10  11  12  13  14  15  16
    nₘ   2  3  4  5  7  8  9 10  12  13  14  15  16  17  18  19.

If all three draws have smaller rank, their stacked differences have affine rank at most 3(nₘ−1). Use 64 vertices on the single-mask list. Starting with the first, there must be t=63−3(nₘ−1) stalls of codimension at least h=4m−3(nₘ−1). For m=1 instead impose the repeated-draw test on the eight prime directions above, giving all 4h pivots. With w=4 in that case and w=1 otherwise, the cost including selection is at most

    J (δ + (binom(63,t) 16^(−wht))^(1/3)) < 2⁻⁷¹,

where δ=2D(1,1) for m=1 and 2·9¹⁶/L otherwise. Each stall test uses a new independent grid sample, after removing all common translations. The estimate needs no full-rank test on the other projections.

## Character costs

Use the split-rectangle test of [separate4](separate4.md#character-and-rank-estimates-on-one-row) on the one-mask lists. With four prospective draws use δ=D(1,2). For each nontrivial partition take the least fourth-root price among available rectangles, then sum over the 63 partitions, including J. This gives Sᵣ<2⁻⁶⁶ for every row. On a Boolean face of v there are at least sixteen vertices in one of the options. Two draws differing on the indicated mask suffice for the same rank-eight test on the double-weight pairs as in separate4. The four failure prices plus the at most eight lost u per row total less than 2⁻⁴⁸ on this face.

Use the two-mask lists for complete constancy of a fixed nonzero form H. With q listed vertices take d=3 draws in the first three rows and d=5 in the last. Each vertex after the first must repeat the entire tuple of differences. With δ=D(2,d−2) each has 4(d−1) independent pivots. Thus use

    Cᵣ = J (δ + 16^(−4(d−1)(q−1)/d))

plus, for rows 1 and 2 only, the price (12/Q) J (1/L + 16^(−4·63/2)). This last price is conditional on a zero opening row with its mass included. It uses two distinct draws on the one-mask list of 64 vertices, since that list needs no opening. All Cᵣ are below 2⁻¹⁸⁵.

On every record for each row take E to be the union of roots of a maximal nonzero minor of the vertex differences over K(u) for each pair subset. Include no roots for rank zero. Then |E|≤e=32·2¹⁶, and all ranks are generic off E. The set does not depend on the Fourier frequencies. In a power expansion first fix the identities and counts of the occupied pairs, ordering by decreasing hits with fixed tie breaking. These choices are independent of the record. Only the at most sixteen **prefix** rank tests for this order enter the possible constant-slice term. A failure there costs at most 1/Q unless the form is completely constant, already counted. Thus use [projective cancellation](../terminal/projective.md#cancellation-on-the-high-axes) with the following error off E, apart from the priced constant slice on rank success,

    bᵣ = 2/(Qp²) + (10⁶+6e)/Q² + 7Sᵣ/Q + Cᵣ + (Σₘ rankFailureₘ)/Q.

The arithmetic gives average bᵣ below .54·2⁻¹⁸⁶. No union over all subsets or frequencies is made. For each threshold and model the sum of the four row bounds uses this average, since each row uses the same square with error linear in bᵣ. Only then minimize over the common squares and models. In particular this does not assert the average bound for each individual row.

## Energy and range

For energy use [the single-row square recurrence](separate4.md#one-row-energy-on-the-regular-part) with these prefix ranks and average error. For range use the one-pair prices bₗ,cₗ of [lastcells](lastcells.md#the-constant-low-slice) and define aₗ=max(bₗ,√cₗ) with the same running minima. For n occupied pairs with counts l₁≥…≥lₙ the reverse membership test for an unspecified u now costs at most

    (1+n²) ∏ᵢ₌₂…ₙ a_{lᵢ}^(nᵢ−nᵢ₋₁).

Indeed if one pair is omitted at the first failed identity, the first j remaining pairs have total rank increase at least n_{j+1}−2. For a deletion after position j this follows from nⱼ≥n_{j+1}−2, and for an earlier deletion the lost increase is at most two. By summation by parts the displayed product follows, since the j-th remaining price is at most the old (j+1)-st price and n₁=2. This product also bounds the all-identity case. The possible root counts contribute at most 1+Σᵢ(1+2(i−1))=1+n². Average over hit assignments with cap one at each n. The checker groups equal counts in decreasing order, choosing their single and double pair labels, assigning their labeled hits by the multinomial coefficient and weighting every double hit by two. The unpriced sum is checked against 28 to the hit count.

On removed values use only the sixteen individual pair tests and the full-row test on each row. Failure costs at most 4·17·2⁻⁷¹ e/Q, below 2⁻³⁸ in units of 2⁻¹³³. At success there are at most two values of rank ≤11 since 3(19−11)>19. Use the rank-twelve word estimate on the others. For energy the pair-rank, finite-collapse and high-endpoint estimates of separate4 still apply using a single changed mask on 64 vertices. In particular the old larger multiplier 4100 suffices for the finite-collapse price.

Finally consider missed activity of mass M. Use the full ceiling 229376 for the range price on ordinary axes and charge all Boolean points on this part at most 16M/Q. For energy fix the earlier record and use all eight fresh opening axes. For each pair take the affine K-span over all Boolean vertices. A physical word constant there is a packed low or high digit in [−32,31] and has energy at most 1024, below 1711.5. By [the pair argument](../terminal/finish5.md#ratio-exceptions-and-boolean-faces) the remaining physical words partition into two independent sets of at most four on the span. Take the positive part of the centered sum for an even power, padding each set with zeros. Jensen over the equal-size blocks, weighted by the pair weights, reduces this to the four-word price of [rare5](../terminal/rare5.py). In detail every nontrivial character on a set of independent forms has bias at most 8/Q by differentiation in one of the eight axes. Bound the even moment by its independent value plus the same Fourier error as there. The independent centered grid moment only increases upon padding with fresh mean-zero centered grid variables by convexity. Therefore the energy price on this part is bounded by integrating the four-word tail against the same pointwise price as before and multiplying by M. There is no assumption of good dispersion on these histories.

In units of 2⁻¹³³ the two checks give

| Contribution | Upper bound |
|---|---:|
| Energy, including missed activity and endpoint charges | .419 |
| Range, including missed activity, point charge and odd-column exception | .528 |

The earlier rank exception below 2⁻¹⁷⁰⁰⁰ fits in the remaining slack to .948. The replay sections are `last_bits` and `mask_differences`. The result places no estimate on the mass violating G. An empty input interval also needs a separate argument, even if almost all other columns are populated.
