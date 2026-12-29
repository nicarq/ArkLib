# L3 at exceptional endpoints without a norm restriction

Use the original [challenge](../Challenge.lean), [column addresses](../columns.md) and [weak root lift](suffix.md). Fix any admissible input and ordinary query and any returned root proposal satisfying that lift. With N₊ as in [mixedpair.md](mixedpair.md), the joint mass of

    reaching L3, max N₊ ≤ 10,500, p₃ < 1/40

plus the L3 exhaustion contribution from p₃≥1/40 is **below 2⁻¹³⁹**. In fact the norm restriction is needed only off the exceptional endpoints defined below. There is no N₅ test. This is a written bound with arithmetic checks. It leaves the ordinary-endpoint complement and requests without the lift open. No part of the test is run by the prover.

The new step is an estimate *on* a polynomial zero set in the L2 point. Even there, most individual physical words of eleven openings can be priced by an independent digit calculation for one word. They need no independence from one another. [divisor.py](divisor.py) checks the counts, geometry and four prices. Use [ncurve.md](ncurve.md) and [packed.md](packed.md) with their checks first.

## Endpoint partition

Use [adapt.md](adapt.md), [star.md](star.md) and the two donor assignments of mixedpair. The same ten fresh point coordinates in K of order Q=q⁴ are used throughout, q=2³²−99. Remove the earlier rank exceptions before pricing any unbounded functions. On the ordinary branch rows 23 and 29 of X₂ have their openings integrated via live faces. They need no Jacobian test. For each of the other rows choose the required nonzero polynomials deterministically from that row alone before drawing the point.

* The first collection contains Boolean-axis equations, the at most nine slope tests per pair on rows 12 and 13 of [basis.md](../terminal/basis.md), and the eight four-lane determinant tests per nonzero row on 16 through 22. Its total degree is bounded by d₁=20+2·16·81+7·8·36=4628. The slope tests include any second axis for the word missed by the first. An identically zero slope is treated by the deterministic case or the second axis, never as a nonzero polynomial.
* The second collection contains the determinant tests on rows 6,14,15, of total degree at most d₂=3·8·36=864.

Call the union of their zero sets H. At every pre-point history its probability is at most (d₁+d₂)/Q<2⁻¹¹⁵. It does not read any varied donor entry on either branch. The first collection is unchanged by the earlier variation used for the eleven opening rows in the product P of adapt.

There is a separate small error. For the ordinary branch change the live face of row 29 from [128,160) to [112,160). These complete groups feed only positions i=3k mod 512 in [320,510), preserving the cyclic cuts of adapt. Use the recursion of [law.py](../terminal/law.py) with the indicator of that subset of the 256-cell face in the first eight axes. At non-Boolean points the two remaining fixed upper bits give a nonzero scalar that permutes the frequency sum. The same one-lane cutoff 2⁻⁹ now loses below 2⁻¹⁴⁹ before the L2 stopping factor. The likelihood bound in mixedpair stays unchanged. Drop this failure only on bounded events. On H use exactly the five-row live faces of adapt, including the one-Boolean-axis cases. Thus the ordinary proof of packed still applies and H can be treated entirely by polynomials.

## A property of the pre-point data

Take X₂ rows r in 14,…,23 and 29. Before decomposing their L2 openings let the physical scalar at index i be Tr(Fᵢ(x)) with x∈K¹⁰. The K polynomial Fᵢ is multilinear. Its value on vertex j is the element Bᵢ(v) representing the linear functional on K that takes a multiplier to physical coordinate i of its product with cell v=X₂[r,j]. This uses [Stock.openingTrace](../StockSource.lean) and the nondegenerate trace pairing. In particular |Tr(Fᵢ(j))|≤16 on every Boolean vertex, with the small representative. Every Bᵢ is K-linear. Within a 128-cell word vector the maps Bᵢ and Bₕ for distinct positions are jointly onto K². On separate banks this follows from their disjoint inputs. On one stride-16 bank use the ring with X⁸=−1 and involution X↦X⁻¹. Proportionality over K would make the two coefficient functionals differ by multiplication by an element of K. By the coefficient pairing, this would put X^(i′−h′) in K for distinct indices i′,h′ in 0,…,7, contrary to the involution. The packing from the input digits is invertible.

We prove the following property outside a pre-point mass less than 2⁻⁷⁴ including the earlier substitutions. For every such row and every nonconstant irreducible polynomial D over K in the point coordinates, **at most one** physical index i of that row can have

    D divides Fᵢ−c for a c∈K with |Tr(c)|>16.

The test concerns these rows alone. For the five-donor branch it is unchanged by the donor variation. A failed property costs below 2⁻¹⁸⁹ jointly with H before L2 selection, by the conditional endpoint probability. One need never multiply by the number of possible D.

### Factors using a low axis

Use one aligned 64-cell face with an individual grid comparison in each row. In 16 through 22 choose any contributing nonzero fixed product, or omit a zero row. Row 23 can use a face of a late product. In 14,15,29 take face indices 3,0,0 respectively. These are interior O₁ or late T₁ entries. In particular the first six axes are exactly the address within a face. The comparisons are the single fixed-product marginal of [marginal.md](marginal.md), the interior O₁ comparison of [nfixed.md](nfixed.md), and [complete.md](complete.md) for the late products. Each comparison is needed only for the indicated local event. Extend field words to whole 32-bit digit grids after charging the earlier exceptions. At a prescribed cell of the face any one K value of Bᵢ has probability ≤16⁻⁴ and a prescribed pair has probability ≤16⁻⁸, by counting scalar pivots on independent letters. Cells within this face are independent on the grid.

If D divides Fᵢ−c then D and its cofactor use disjoint variables because degrees in each variable add. Suppose D uses s of the six low axes with 1≤s≤5. On the chosen face display Fᵢ in the two groups of low variables, transposing so the sizes a,b have a≤b. The matrix is a constant plus an outer product. Subtract the first column from all others. The remaining a by b−1 matrix has rank ≤1. One pivot, its row and column, and the subtracted column determine all entries, with the all-zero difference case included separately. This costs at most

    (1+ab) 16^(−4(a−1)(b−2))

in probability. The estimate includes constant faces. It holds for any specified split, without enumerating the factor or c.

If D uses all six axes, two such coordinates have collinear pairs of values on the 64 vertices. Two distinct pairs determine the line. If all pairs agree use just the first. At any further vertex the affine line imposes a nonzero K-linear constraint, so the cost is at most (1+64²)16^(−4·62). Use a union over splits, faces, rows and positions as in the checker.

### Factors using only high axes

Such a D depends on at least one of the four high bits. All its Boolean values must be nonzero, since otherwise the trace of c occurs at a vertex. Two faces whose indices differ only in bits used by D give arrays related pointwise by

    Fᵢ′ = d Fᵢ + (1−d)c,    d∈K*,

where d is the ratio of the values of D. In 14,15 and 29 take the previously selected face and the face toggling one used bit. The first face has the independent grid comparison through the partner. For two interior faces use them together. The only other partner for row 15 is in the fixed F products, retained by the interior comparison on the setup prefix. For row 29 all partners either are late digits or belong to the remaining X₂ kept by complete. At a fixed partner the first face must belong to the span of the partner and the constant vector. This costs at most (1+64²)16^(−4·62), also covering a constant partner.

For rows 16 through 23 there need not be any such independence. Choose instead two faces differing in bits used by D, at which its values differ. This is possible since D is nonconstant and multilinear. Now d≠1. Every face here consists of half a T₁ product, with eight cells of 128 field words expanded into eight radix-16 planes. Specifically for underlying cell k and digit j the face offset is

    16 floor(k/2) + 2j + (k mod 2).

Recombine the displayed affine equation with coefficients 16ʲ on both faces. The definition of digit recovers each word in the field, and the packing and Bᵢ are linear. For k=0,…,7 the resulting linear functions on the earlier setup must take the same nonzero value (1−d)c Σⱼ16ʲ. Here and only here the restriction to a high-axis divisor lets one use a common d on all eight planes.

For the fixed products, use their actual joint linear map on the uniform prefix before stopping. If a late product occurs in row 23 use the independent field substitution of complete, retaining the fixed products, then drop the earlier restrictions for the prefix marginal. The independent late values are whole big ring elements. The eight linear functions are successive shifts by 128 positions of a single K-valued function on this joint uniform space. Indeed shifting the setup polynomials and any substituted products by X⁻¹²⁸ commutes with the fixed multiplications and moves the next cell into the first cell of the indicated half. If the initial function vanishes the required event is impossible. Otherwise choose a nonzero prime-field component. Its eight shifts are linearly independent over the prime field. A nonzero linear combination corresponds up to a unit to a nonzero polynomial of degree ≤7·128<1024. It acts invertibly on every big slot by the two degree-1024 factors of X²⁰⁴⁸+1. Precomposing a nonzero functional with this map cannot give zero. Thus even merely requiring equal component values costs at most q⁻⁷. Sum over at most Q ratios and all face and row choices. The common value was never fixed in the count.

All these tests concern bounded events on the marginal of X₂. Their use of the opening, product and stopped comparisons costs less than four in each bound including the grids, with earlier additive errors below 2⁻¹⁶⁰. The inequality for `mixed+single+high+adjacent` in the checker has slack for these errors.

## Counting values on a zero set

Two coprime polynomials of positive degrees d,e in m≥2 variables over K, with d+e<Q, have at most de Q^(m−2) common K zeros. Here are details to keep the constant explicit. Make a linear change in a direction on which both leading homogeneous parts are nonzero, possible by the polynomial zero bound. As univariate polynomials in that direction their leading coefficients are nonzero constants. The resultant is nonzero by coprimality. Its degree in the base variables is at most de. Indeed in the Sylvester determinant the coefficient of power i in the first polynomial has degree at most d−i, and analogously for the second. In each term the sum of selected powers before the row shifts is de by subtracting the shift sums from 0+⋯+(d+e−1). At a base point with l distinct common roots the matrix loses at least l ranks, by the l independent evaluation vectors. Constant row operations then put l rows in the point ideal, so the determinant has order at least l there.

The orders of a nonzero polynomial of degree b in n variables sum to at most b Q^(n−1) on the field grid. Induct on n, the univariate case being the root count with multiplicity. For degree k in the last variable take at a fixed base point the first nonzero Taylor term in its leading coefficient, of order j. The same base monomial in the full expansion has coefficient a univariate polynomial of degree k. Each total order is at most j plus that univariate order. Sum over the last variable and use induction on the leading coefficient of degree at most b−k. Applying this to the resultant proves the claim.

Factor each nonzero endpoint polynomial over K and union over its nonconstant irreducible factors D, charging each degree d to its collection. For any physical coordinate not singled out in the preceding property, either D divides Fᵢ−c for a short trace c, or the number of points with D=0 and Fᵢ=c is at most 10d Q⁸ for each c. The latter follows from the counting lemma, including the empty case of a nonzero constant difference. Thus after interposing the indicator of D=0 each scalar has one of the following upper comparisons.

* For a variable coordinate use 10d/Q times uniform on K and hence uniform on its prime-field trace. Extend to the complete radix-16 grid at density η=2³²/q.
* For a fixed short trace use total mass d/Q. The eight squared digits in this case are bounded by 64,1,0,…,0 in order. Under eight uniform letters the probability of exactly one −8 and seven nonzero letters different from −8 is (8/16)(14/16)⁷. This exceeds 1/10. Thus for a nonnegative symmetric increasing function the same 10ηd/Q comparison holds.

## Pricing all eleven rows

Fix any of the increasing convex log prices Uₖ of adapt after the response integrations. Each is the same for the eight planes of row k. In that row discard weight two to its deterministic ceiling of 128 energy per plane. Include the possibly exceptional physical word from the property in this weight. Fill out the two units by splitting another weight if needed. If oⱼ is its physical energy in plane j and vᵢⱼ the squared digits of the remaining coordinates, then

    oⱼ ≤ Σᵢ (wᵢ/222)(128+222 vᵢⱼ),      Σᵢ wᵢ=222.

The weights here are those of the repacking at the next level. Apply Jensen first to Uₖ and then to the exponential. The remaining test on one word is symmetric in its eight digit planes. At any positive s the row price on D=0 is bounded by

    (10ηd/Q) ( E_digit 2^(s Uₖ(128+222 digit²)) )⁸.

Use Hölder with equal weights for rows 14,…,23,29. This charges 10ηd/Q just once even at full dependence. The choice of the discarded coordinate can depend on D and all the pre-point data. The argument holds at each retained history. Summing over D in collection h replaces d by dₕ, with no normalization at singular points.

## Combining with the translated norms

Follow [scorewide](scorewide.md), [adapt](adapt.md) and [packed](packed.md) through the positive image and donor integrals on H. Use the five common donors, a single mask bound b=35 in [maskgrade](maskgrade.md) and [packlaw](packlaw.py), the 29-bit residual allowance for each of the four choices of B below and no global norm tilt. The H indicator can be used in paying each residual because the unselected pre-point history fixes the images. The bound on H is uniform there. The remaining pre-point restrictions and M=max N₅ are fixed through the donor integrations. All T₂ indicators have disappeared after their consequences are taken. The pre-point history in the divisor step can use the actual marginal on which the five donors have been removed. It does not require the 43 interior O₁ values to remain fresh through a test on M.

On a band with M≤N use the prices Uₖ from [adapt.grade](adapt.py) at that ceiling. Cap rows 6,12,13 at 14336 per plane. The five donor openings are already included. Split the product P on the eleven rows of the earlier projection in adapt with weight t=1/n. Assign the remaining weight w=1−t to the eleven rows of the divisor comparison with the lower M test. In that factor the eleven equal Hölder powers give s=11/w above. It retains the indicator of the relevant collection. Taking its w power leaves the mass of the lower M test raised to w. For the lower test use [ncurve](ncurve.md) with the five means on the unselected marginal, already including its earlier comparisons. The estimates can be applied on the original marginal after dropping the upper ceiling, before the stopped factor, since the earlier restrictions only decrease the mass.

In the P factor drop both M restrictions. For the first collection retain its indicator through the joint comparison of the eleven rows. After this comparison drop the projection restrictions and use its conditional d₁/Q estimate. For the second collection discard its indicator in this factor. The two cases together give a common upper multiplier

    (10η d₁/Q)^w (d₁/Q)^t + (10η d₂/Q)^w ≤ 2^(−c).

The reciprocal powers are checked as integer powers in divisor.py. Thus the endpoint charge in log₂ units, after the fixed donor and tail charges, is at most

    8 Σ_{k=6,12,13} Uₖ(14336) + Σ_{k∈R} pair(Uₖ,t)
      + (8w/11) Σ_{k=14,…,23,29} log₂ E_digit 2^((11/w) Uₖ(128+222 digit²)) − c.

Here R is 0 through 11 except 6, with pair from adapt. This formula is for upper bounds on joint masses. It uses no co-occurrence assumption on the two endpoint collections. The common density costs, including stopping, are bounded above by four as in adapt.

| M band | B | n | c | Lower bound on exponent before lower M test | Extra lower-test credit |
|---|---:|---:|---:|---:|---:|
| 0 through 10,000 | .30 | 20 | 109 | 146 | 0 |
| (10,000,11,000] | .26 | 20 | 109 | 137 | 11w |
| (11,000,12,000] | .20 | 25 | 110 | 129 | 18w |
| (12,000,13,000] | .16 | 25 | 110 | 123 | 26w |

All four exponents including the last column are at least 146. The M>13,000 case alone costs ≤2⁻³³ before the extra 115 endpoint bits. The failed mask test costs at most 5·2⁻³⁵ after the common overlap exclusion, also before those 115 bits. On bounded events apply the first-passing price once. The four residuals cost at most 1.05·4·2⁻¹⁴⁴. Use the ordinary schedule of packed on Hᶜ within the N₊ test. The final sum in divisor.py includes both branches and the remaining exclusions and retry bound of [stark_checks.py](stark_checks.py). It is less than .522·2⁻¹³⁹. There is no claim on Hᶜ outside the N₊ test.
