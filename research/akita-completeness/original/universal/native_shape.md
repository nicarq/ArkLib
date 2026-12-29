# Pricing the local fixed-row tests before root selection

This is a sufficient criterion for [shape.md](shape.md) using [StockSource](../StockSource.lean) before the root draws. It does not price the root lifts. On either CRT sign write L for the degree-1024 field. The matrix F consists of 60 rows of root response digits and five rows of fixed root opening digits. In particular R=60 plus the rank of the five opening rows on the full 256 columns is an upper bound for its rank on this sign. One may use any verified upper bound R instead, for example omitting identically zero rows. If R≤1 there is no condition.

For each of the 84 correction sets C and both signs, require an R by R minor on C with the following certificate. The criteria can differ by call and sign.

* Use any selected set of root blocks. Regarding each of their masks as a single field element in L, the inspected matrix is affine in these elements with all other masks fixed. Each variable's coefficient matrix has rank at most one.
* Its determinant polynomial is nonzero. It suffices to exhibit a specialization over L with nonzero determinant if all coefficients including the constant part are fixed. When the constant part depends on the unselected masks, it suffices to specialize the linear part alone to a nonsingular matrix. This certifies a nonzero degree-R homogeneous term for every constant part. If some rows are fixed, keep those rows intact in the specialization and use the linear part on every other row, testing the top homogeneous term of degree equal to the number of those other rows.

In fact the required condition on the determinant is just that it has a squarefree leading monomial in some lexicographic order for every fixed setting of the other masks. This more general version permits coefficient matrices of higher rank. With rank at most one per variable its determinant is multilinear by column expansion. No independence of the two signs or of distinct determinations of a minor is required.

## Verifying affineness on native digits

For one sufficient check write the native column c in block b as a sum of six polynomials with weights 8^d, d=0 through 5, over the integers. For each d and each residue modulo 32, suppose the sum of absolute coefficients across blocks and positions with that residue in this digit plane is at most one. The negacyclic convolution with the expanded masks then has coefficients between −2 and 2 in every plane, since their support lies in the multiples of 32. These are already balanced radix-8 digits. Their weighted sum has magnitude at most 2·(8⁶−1)/7, within the representative interval. Thus at any inspected entry 256t+j=6c+d, t<60, the field representation is the linear sum of the projected plane multipliers times the expanded masks. It is enough to check columns contributing inspected entries. Columns untouched by selected blocks give fixed matrix entries given the remaining masks and require no digit test. The rank-one check is automatic when the selected block only contributes to one inspected row.

For instance an isolated monomial column of amplitude 1, 8 or −64 in a selected block supplies a scalar multiple of its fresh mask in digit plane 0, 1 or 2 respectively and zero in the others. Use distinct selected blocks for pivots on distinct rows and columns, requiring they contribute nowhere else in the inspected minor. If the remaining fixed rows have a nonsingular minor on the remaining columns, the coefficient of the product of all pivot variables is nonzero whatever the other matrix entries. The criterion also permits general rank-one coefficient matrices, without a designated pivot pattern.

## Price

By [StockSampler.rootMask](../StockSampler.lean) each root block uses one independent 128-bit word. The support count satisfies

    choose(64,31) choose(33,10) ≥ 2^87.

The two combinatorial ranks recover the support sets by the greedy unranking bijection. For clarity, in a k-subset rank below choose(n,k), the largest index i satisfying choose(i,k)≤rank lies in [k−1,n−1]. The residual rank is below choose(i,k−1) by Pascal's identity, so recursive unranking and recovery work by induction. The remaining 41 sign bits are recovered on their supports. Projection to one sign is injective on these masks by the short-coefficient pair argument of [grouped.md](grouped.md), so every atom has mass 2⁻¹²⁸.

Let p be a polynomial whose lexicographic leading monomial is squarefree of degree m. For independent variables with atoms at most a, the probability of a zero of multiplicity at least one is ≤ma and of multiplicity at least two is ≤choose(m,2)a². Use induction starting at a nonzero constant. For the first variable appearing in the leading monomial write p=xA+B. Lexicographic order makes this linear and the leading monomial of A is again squarefree of degree m−1. Away from A=0 a zero specifies one value of x. At a multiple zero A must vanish. If A has a simple zero, some partial derivative of A is nonzero and the corresponding partial derivative of p specifies one value of x. Otherwise use the induction bound for multiple zeros of A. These two recurrences give the claims.

If rank on C is less than R−1, all cofactors of the minor vanish along with its determinant. Therefore every first derivative vanishes. Applying the second bound conditionally on all unselected masks and taking a union over signs, calls and prospective indices bounds the joint probability of a selected failure by

    4096 · 2 · 84 · choose(65,2) · 2⁻²⁵⁶ < 2⁻²²⁵.

This count does not condition on successful selection. For each prospective mask table entry use the affine minor formula on the passing event, then drop that event in the polynomial estimate. If the rank on C is at least R−1 then the rank increment in shape.md is at most one. No conclusion about any shape is drawn from the global rank of the native input alone.
