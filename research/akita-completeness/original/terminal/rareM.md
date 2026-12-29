# Charging an opening with partial rank on sixteen columns

Use [localM.md](../universal/localM.md), including its fixed stack test of size 4n on each of the 256/n blocks. Its exceptional L1 point bound alone is too large to discard. The next calculation includes **all** such points. It allows the original input to reveal some or all of the first 256 big slots. It does not show that the stack test, the other L4 comparisons or the trace and shape hypotheses hold for every input.

Use the four-mask allocation 11,8,8,4 of [localouter.md](../universal/localouter.md), measured in groups of 16. On these columns assume the same positive integral comparison as [pairedshape.md](pairedshape.md), including the removal of the binary readings. Assume its opening and T₃ prices apply before that comparison and its two matrix estimates on the relevant exteriors, also on exceptional L1 points. These are separate requirements when using a local lift. In particular [open12.md](open12.md) proves its price on stronger root hypotheses. Require the ordinary paired trace price L≤11.38 and the [restricted trace price](../universal/raretrace.md) L≤23.6 on the three point sets below. The latter needs only δ≤14 and at most 37 lists as specified there. The weighted alternative in pairedshape.md uses the same log ceilings with the excess term included.

On these conditions the first line of the L4 calculation, for p₃≥1/40 and p₄<1/40, costs <2⁻¹³⁰ including the common absolute allowances of that line. Earlier exclusions remain separate. The additional price for the positive losses below is <exp(−94.6). The following are mathematical estimates on the unmodified honest law. [rareM.py](rareM.py) verifies the arithmetic.

## A multiplicity estimate

In each test use the allowed directions specified by localM.md and let d be the sum of the dimension losses on the tested outputs. The actual joint affine output has codimension at most d, because the tests use separate pure signs or bands, or the whole pair. For each part choose the test as a function only of fixed root data. The directions and the map on them use only those data and the independent L1 point. Correction of B₀ in the exterior is invoked on good paths as in localouter.md. No directions for an unrelated band are needed beyond those permitted by the test.

If a test of output dimension n loses at least k ranks, each of the four determinant polynomials in localM.md vanishes to order at least k. Indeed after translation to the point, any determinant term with fewer than k nonconstant columns uses more than n−k columns from a matrix of rank at most n−k. This also works in positive characteristic without taking derivatives.

Write m for the maximal ideal of the point over the algebraic closure. The four determinant equations therefore lie in mᵏ. Powers for different points are comaximal, so their common quotient maps onto the product of the local polynomial quotients by these powers. Each has dimension binom(k+3,4), by counting monomials of total degree below k. The leading-power argument in localM.md bounds the dimension upstairs by (12n)⁴. For a constant full-rank section there are no failures. Averaging over the frozen coordinates and taking the union over g=256/n tests gives

    Pr[d>t] ≤ g (12n)⁴ / (q⁴ binom(t/g+4,4))

when g divides t. For t=0,40,128 this is ≤2⁻⁸¹, 2⁻⁹⁷, 2⁻¹⁰³ respectively for every allowed n. Use these upper bounds p for the disjoint parts d=1…40, 41…128 and 129…256. The d=0 term can just use the ordinary bound. This partition retains the earlier distribution of root proposals.

## Using the remaining affine dimension

Apply the openings and the other implications before the two integrals exactly as in pairedshape.md. Keep the appropriate point part to the end. In the M branch after Cauchy fix the retained observations, prospective masks and other translations of the 16 responses. Let y be the coefficient of L_M **after** doubling, rounded up as in reflected.missing. If d≤t the M pair has density ≤qᵗ relative to a uniform pair of ordinary field products. In the first two positive-loss parts apply Hölder at power h=48 and 108 respectively to this exponential alone. Its log price before taking the square root is at most

    (t log q + log E_uniform exp(h y L_M))/h.

This uses the density's integral at most one. Drop restrictions on the affine fiber after keeping their implications. Extend the uniform pair to the full grid using the already reserved density. There are 16 independent cells. At fixed parity the even-image argument of [signedlag.md](signedlag.md) gives independent uniform residues modulo 16 within their parity classes, on the **untilted** grid. For a residue j in [−8,7] the larger lifted square is (16−|j|)². Thus for each cell take the product of the larger of the two parity averages at each site, with 32 weights one and 96 weights two. No independence of the parity vector is asserted. For d>128 use L_M≤16·224·256 directly.

Replace just the term missing in the log estimate of pairedshape.py by half this new upper log. The checker multiplies its previous rounded upper by the exponential of the difference of the two numerical charges, rounded upward. Use the scaled measure of raretrace.md and multiply by p after both Cauchy factors, once per positive-loss part. Common absolute exceptions are on the original paths and counted once on the ordinary line. The rank tests on input, the 62-product comparison, the point estimates and the initial fixed-history inequalities retain their own hypotheses.
