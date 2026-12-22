# One set of pivot words for each affine row

[The shifted ordinary calculation](boundary.md) improves the block-6 dimensions used below. For all original fixed requests with global deficit Δ≤8, this gives the following comparison exponents for characters active on both components. All 120 response targets give at least 143 bits through Δ=7. At Δ=8 only the first two targets of block 6 can require a special price, and only if its own local deficit is eight. They give at least 87 and 104 bits, respectively. There is no separate local or column-deletion hypothesis. The 85-bit and 143-bit requirements here are those of [the price calculation](../lanes/README.md). The arithmetic for these stronger results is in [edge_shift.log](edge_shift.log).

## Before shifting the observations

Take an admitted root and ordinary query before the setup. For a block b in 0–11 write δ for the sum of the two rank deficits of its 128 native labels. Assume δ≤8. For blocks 6–9 the independent B0 comparison and loss from [the shift argument](../shifted/rotation.md) apply through global deficit Δ≤8, which also implies δ≤8. No deletion or local rank test is needed under that global hypothesis. Use [one raw proposal](../../historymass/README.md#experiment) and the [extended image law](../residues/translation.md). The bound below is on the absolute expectation of each nonconstant additive character of a single extended response image active on both components, before imposing unrelated passage conditions. Preserve the setup-independent information, passing L0 coins, and first-list fiber as in the cited comparison.

* Every block other than 6 gives at least 143 bits for all ten targets, even at δ=8.
* Block 6 through δ=6 gives at least 196 bits. At δ=7 it gives 123, 150 and at least 200 bits for the first, second and all later targets ordered by decreasing intersection z. At δ=8 the corresponding results are 50, 76 and at least 200 bits.
* For one component the same method with smaller dimensions gives the separate values in [capacities.log](capacities.log). For block 6 take the better of these bounds and the shifted estimates. For the half tests only the bounds on characters active on both components are needed.

An exponent e bounds the bias by $2^{-e}$. These are comparison-law estimates for use in the same Fourier prices. The actual raw B0 comparison failures, clipping, early selection transport and other groups must still be charged separately. The estimate averages over the original masks.

## Geometry and conditioning

Use the notation in the [translations](../residues/translation.md), [eight classes](../residues/shifts.md) and [two bases](../lanes/labels.md). All 128 labels are included, even unused words. The 44 rows containing the native labels partition these labels into disjoint sets. The native words in one residue class D mod eight, conditional on the other classes C, have an affine uniform law of deficiency at most 1024δ. The direction subspace is a module over the ring with two factors of degree 128 in labels.md. For these conditional native words, let E₀(S) be the linear equations supported in the rows of S. Thus E₀(S) has dimension 128 K(S) with K(all)≤8δ. This follows also by projecting the direction module onto the chosen labels.

Now on a fixed first-list fiber further condition the translated inner average on T_C and the entire second list. Use all original ordinary measurements indicated there. Denote the equations on the chosen rows by E(S), including those induced by the two lists. Let D(S) be dim E(S) − dim E₀(S). We have D(all)≤d, the combined scalar cost of the lists. Both K and D are nondecreasing by inclusion, the latter because E(S)/E₀(S) injects into E(T)/E₀(T) whenever S⊆T. The direction spaces are determined by the linear parts, known on the first-list fiber before any L1 masks or translations. For row i in S write kᵢ and dᵢ for the increments of K and D on adjoining i to S without i. Then

    cᵢ = 128 kᵢ + dᵢ

is the codimension of variations in that row alone in the marginal affine law on S. Indeed the restriction of the defining equations E(S) to row i has kernel E(S without i). The direct sum of these row-alone spaces is inside the joint direction space. Partition the marginal affine law into cosets of this direct sum. Given a coset, the row coordinates now have independent uniform affine laws with exactly these codimensions. There is no independence assumption about rows before this step.

Choose the residue class as in the shift calculation. The uniform translations v preserve T_D, the first list and the second-list readings on D, with the zero and triple constraints on the logical K(v) on D. Write Γ for their uniform image γ. For J complete slots we can take the following lower bounds g for its dimension. A target of index j counting from one has z≤⌊32768/j⌋.

    both components     256 J − a − min(2112 + 16δ, ⌊(z+512)/8⌋)
    one component       128 J − a − min(1024 + 8δ, ⌊z/16⌋)

The class may depend on the character. The independent substitution for B0 where needed precedes this argument exactly as in the source. The first-list conditioning may leave only an affine law for U, invariant under all the translations just specified.

## Pairing only the masks we use

Let S be a nonempty subset of the 44 native rows chosen by the direction spaces before drawing L1 masks. Condition on all masks outside it. For the extended image character fₘ(U) with the remaining masks m, set B=|E fₘ(U)|. Cauchy on U gives

    B² ≤ E_{m,m'} |E_U fₘ(U) conjugate(fₘ'(U))|,

with m,m' independent copies of the S masks. For each fixed pair apply the same translation inequality as [the translated comparison](../residues/translation.md) to the product character inside this expression, squaring that inner absolute value. Inside the resulting average fix T_C and the entire second list for U. On C the original and translated sources of both copies are then known for given v, so the C phase is affine in U. On D the sources are unchanged under translation. The triple condition recomposes the ordinary integer response exactly, including on the extended law. Thus the D phase is γ paired with the sum, over i in S, of the mask difference μᵢ times the original S1 row of native digits on complete slots. All contributions of other rows cancel, including any suffix offsets. Fixing S therefore calls only for the marginal native law on S, even though v preserves T_D on all 128 labels.

After averaging the affine phase on fibers with these native readings one obtains zero or a linear tilt and a constant by choosing an affine lift. Now use the independent row cosets above. The absolute conditional average is bounded by a product of row factors, each the absolute mean of a digit character times an arbitrary affine tilt. The cosets and their probabilities are independent of γ. The tilt can depend on v, earlier answers, masks and the coset.

## A fourth power removes the tilt

On a uniform affine row use a base point to identify it with a vector space. If the row's untilted character is f, the fourth power of its tilted absolute mean is at most

    G(γ) = E_{x,h,k} f(x+h+k) conjugate(f(x+h)) conjugate(f(x+k)) f(x).

Here x,h,k are independent uniform in the underlying vector space. To prove this, write the squared modulus as the average of f(x+h) conjugate(f(x)) times the constant tilt derivative in direction h. Apply Cauchy in h and expand. In particular G is nonnegative. This is AffineMaskRows.parallelogram with its final square expanded by AffineMaskRows.square.

Take p independent copies of this parallelogram. For each word let X be the sum of the p signed vectors of eleven digits on its four corners. The digit weights 8^l recompose to zero in F on each signed vector, hence also on X. Each X thus lies in a fixed ten-dimensional space. Averaging G(γ)^p over γ by orthogonality asks for the probability that the full list of X is annihilated by every transposed row coefficient from Γ.

When μᵢ is nonzero it is a short unit preserving D. As in [the translated comparison](../residues/translation.md) the rank of this system on the formal ten-dimensional spaces is at least g−κ hᵢ, where hᵢ counts native groups with all eleven layers in complete slots of the row. Indeed the kernel on one word is precisely the geometric string of phase coefficients. The same shifted disjointness works for the transposed mask difference on one component. Thus κ=32 on both components and 20 on one.

Solve for cᵢ pivot words in the affine row in terms of the remaining independent free words. Restrict the coefficient equations to those vanishing on every pivot's ten-dimensional space. This loses at most 10 cᵢ dimensions once by rank-nullity, as in AffineMaskRows.eliminate. The surviving equations involve only free words, with rank at least

    rᵢ = max(0, g − κ hᵢ − 10 cᵢ).

This is the reason we need only one pivot set. We do not discard any dependent factor from a signed or complex average. The restriction now enlarges an orthogonality event.

## Exact carry probabilities

For each free word the four corners are uniform on the additive parallelogram over F, since the first three are independent uniform and the fourth is determined. Across free words and across p copies these draws are independent. Write four centered signed integers z₁,…,z₄, with two positive slots and two sign reversals, so their sum is Qq for Q in {−1,0,1}. Their digits range in [−4,3] on the first two slots and [−3,4] on the sign reversals. First reveal Q. When j low digits have been revealed, let n=8^j and lᵢ be the signed low prefixes. The remaining upper integers tᵢ=(zᵢ−lᵢ)/n are uniform in the integer box

    ceil((−M−lᵢ)/n) ≤ tᵢ ≤ floor((M−lᵢ)/n),    M=(q−1)/2,

subject to the one equality Σ tᵢ=(Qq−Σ lᵢ)/n. The next signed digits are determined by residues mod eight in the indicated alphabets. For each digit tuple the number of completions is obtained by the same box count one level higher. The inclusion-exclusion formula for lengths Lᵢ and sum t after subtracting all lower endpoints is

    Σ_{J⊆{1,2,3,4}} (−1)^|J| binom(t−Σ_{i∈J} Lᵢ+3,3),

with a zero binomial when the upper argument is below three.

[wraps.py](wraps.py) enumerates all possible interval endpoints by intersecting lower-prefix ranges with the conditions giving those endpoints. For fixed endpoints it enumerates every integer sum allowed by the resulting ranges and Q. It checks the sum of the completion counts. Each conditional law P for the next signed-digit sum lies on an arithmetic progression of step eight. The p=1 atom is at most 463/683. For even p, the atom of a sum of p independent possibly different conditional laws is at most the largest pth absolute Fourier moment among the laws by Fourier inversion and Hölder. For one law this moment equals the sum of squares of its convolution with itself p/2 times. The step is a unit in F, and the small support never wraps in computing those squares. The exact checks give atom bounds 2^(−L) as follows.

| p | 1 | 2 | 4 | 6 | 8 | 10 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|
| L | .560 | .967 | 1.476 | 1.780 | 1.990 | 2.149 | 2.280 |

The first ten signed sums are free coordinates on the formal ten-dimensional space, as the eleventh is fixed by recomposition. Expose the words and then the layers in this order, revealing all p copies' actual signed digits at each layer. Select independent columns of the equations backwards from the end of this order. Each selected scalar sum is forced by the earlier revealed values, since every unselected column lies in the span of later selected columns. Conditional on every previous answer the same atom bound applies. Hence E_γ G(γ)^p≤2^(−L rᵢ). No independence between layers of a single word is asserted.

## Recombining rows

For n=|S| define L(n) by linear interpolation of the table at p=n/4, including (0,0). The same moment inequality holds by log convexity for this power since G≥0. Hölder with n equal exponents on the translated average bounds the squared absolute pair correlation by

    ∏_{i∈S, μᵢ≠0} 2^(−L(n) rᵢ/n).

Neither the row-specific character nor a coset is averaged as though its γ were independent across rows. The n factors use one common γ. Take the square root for the absolute pair correlation. The original unselected masks have 2^129 equiprobable values per row, independent over rows. Equality on a row thus costs exactly 2^(−129). Therefore

    B² ≤ ∏_{i∈S} (2^(−129) + 2^(−L(n) rᵢ/(2n))).

For target b bits it suffices that 2b≤100n and every rᵢ be at least

    R(n)=ceil((4b+.001)/L(n)).

Indeed the ratio of each factor to 2^(−2b/n) is bounded by 2^(−29)+2^(−.001/(2n))≤1. For 0≤x≤1 one has 2^(−x)≤1−x/2 by the chord, and n≤44. For sizes with 2b>100n use R(n)=1000000 to make these sizes ineligible.

## A subset certificate

Let h₀=min hᵢ, uᵢ=ceil(κ(hᵢ−h₀)/10), and

    Cₙ=max(0,1+floor((g−κh₀−R(n))/10)).
    Pₙ(w)=min_{k≥0} (w k + max(0,Cₙ−128k)).

The test is Σ_{n=1}^{44} Pₙ(w) > 8δ w + d + Σ uᵢ for some nonnegative integer w. Use AffineMaskRows.rows with cost w K(S)+D(S)+Σ_{i∈S} uᵢ and these prices. It gives a nonempty subset on which every row has w kᵢ+dᵢ+uᵢ < Pₙ(w). One can see this by repeatedly deleting a row that costs at least the current price until no such row remains. An empty set would contradict the strict total inequality. Thus 128 kᵢ+dᵢ+uᵢ<Cₙ and every required rank bound follows. The 14-group case with Cₙ≤256 has the arithmetic implication AffineMaskRows.discrete.

[capacities.py](capacities.py) verifies the exact rational inequalities for the carry powers and the subset test, the layout and each integer weight by sorted marginal savings. At block 9, δ=8 and target exponent 143 the unshifted margin is 21. At block 6, δ=7 and exponent 85 it is 465. Only the integer powers enter the check. The decimals from [wraps.py](wraps.py) are for inspection.

## Scope of the formal results

[AffineMaskRows](../pool/modules/AffineMaskRows.lean) uses PrefixPhase.real_average, PrefixPhase.paired_average, PointBox.multiply and WidthRank.restricted. The argument also uses [DigitShear.difference](../pool/modules/DigitShear.lean), [ResidueRank](../pool/modules/ResidueRank.lean) and [RowMoment.holder](../pool/modules/RowMoment.lean) with the indicated hypotheses. The [block-6 proof](boundary.md) uses two further checked modules. The physical correspondence, probability argument, rank decomposition and integer enumeration are outside these Lean proofs.
