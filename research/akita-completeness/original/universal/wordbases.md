# Two disjoint bases for dependent native words

Use [halfbands](halfbands.md) and [rankcarry](rankcarry.md), with their Stock input, prospective masks, logical B sites, fixed projection implication and common L1 indicator I. Replace the independence test for X as follows, keeping the dimension cost d measured on all T, including omitted words. Run [wordbases.py](wordbases.py) with the original checks.

Let X be any sublist of T. Let Y include all remaining C readings, including omitted T words. Over the prime field let R annihilate the space of variations in X keeping Y fixed. Put R₀ equal to the annihilator of the marginal image of X. These are fixed subspaces with R₀⊂R. For a matrix with row space R of rank m require two disjoint column bases P,Q supported on whole words of X, those contributing all eleven digits. Use

    c = Σ_omitted (ℓ−1) + 20m.

The halfbands threshold remains sufficient. No full rank of T is required.

## Two squares

Use joint linear coordinates (X,Y,V) on the original setup, with independent complementary coordinates V. Given Y, solve P in terms of all the other X coordinates, which are independent uniform words. As in rankcarry hold J, the outside digits on each partial word. At fixed Y,V,J pair the free bases. On whole words use independent redraw. On a partial coordinate with interval length n use the symmetric stochastic kernel in its consecutive integer coordinates

    H = floor((3n²+1)/4),
    K(x,y) = (n−|x−y|)/H + 1{x=y} (1−Σ_z(n−|x−z|)/H).

H is the largest row sum of the unscaled triangle, attained at the center by summing distances. The triangle is positive semidefinite since it is the overlap Gram of length-n translates. The added diagonal is nonnegative. Thus K dominates averaging onto constants in positive semidefinite order, by uniform stationarity and the decomposition into constants and their complement. The product kernel retains this property. This bounds the inner squared conditional mean in the first Cauchy inequality by the corresponding paired kernel average.

Record which component of K was used at every partial word. For the second square redraw the base given Y,J, these indicators and the free increments e. The first setup increment is a fixed linear function of free e with zero Y,V variations. Thus the A factor is constant in this second Cauchy inequality. The four X coordinates are x,x+e,x+f,x+e+f. The common-translation argument on ker T applies verbatim. A setup translation there leaves X, omitted words and all pair probabilities unchanged and translates Y by an allowed shift at fixed X. The independent V coordinates translate together. Apply the projection implication on the four passing corners, then drop the remaining indicators.

## Reference law

On a partial word in the triangular component e determines the ordinary integer increment, with the same radix rescaling for suffixes as in rankcarry. Given e the two bases are independent uniform on the intersection interval of length n−|e|. Thus each allowed parallelogram has weight 1/(nH) conditional on J, since the e probability in this component is (n−|e|)²/(nH). The diagonal component gives zero alternating difference. Keep its actual distribution. For whole words use uniform independent x,e,f. Take the independent product of these reference distributions over X, including the original J law.

After averaging Y the actual law of X corners is this reference with constraints

    x ∈ R₀^⊥,   e,f ∈ R^⊥

and constant density q^(dim R₀+2m) on the constraints. Indeed the base x averaged over Y is uniform on its marginal image. At fixed x all further sampling on the free coordinates depends only on them and the kernel choices. In the second square the conditional base on each free coordinate is computed from a uniform free word before holding J, component and e, independently of Y. The increments on P are uniquely forced. Their original two reference coordinates are independent uniform, so the two constraints give q^(2m), in addition to the marginal x factor.

## Modulations

For a fixed projected character let F(x) be the unit phase on the selected digits of one word. Let C(γ,α,β) be the expectation under its reference law of

    F(x+e) F(x+f) overline(F(x) F(x+e+f)) χ(γx+αe+βf).

For every word,

    |C(γ,α,β)| ≤ C(0,0,0).

Indeed fix J on partial words. The diagonal contribution is bounded by its total mass. For the triangular component at fixed e, putting y=x+f, the sum separates into two factors on the same allowed interval for x and y. Their modulations have frequencies γ−β and β. Cauchy over e bounds the absolute value by the geometric mean of the zero-γ, zero-α expressions with frequencies β−γ and β. These expressions are nonnegative sums of squares. Interchanging e and f preserves the constant parallelogram weights, so each is bounded by its unmodulated version by dropping the phase on e outside the squares. The same proof applies with uniform whole words. Average over J.

Expand the three constraints by character orthogonality. The normalization cancels the density factor exactly, giving a sum over γ∈R₀, α,β∈R of products of these C. Bound every nonbasis word by its unmodulated value. For the two bases use Cauchy between their products. Each squared sum is at most one. On each basis the three frequency restrictions are jointly injective and the sum extends to all triples at each coordinate. Parseval gives Σ|C|²=1 there since the input function has modulus one on the uniform field cube. Thus the whole characteristic is bounded by the product of the unmodulated terms of nonbasis words.

## Partial-word arithmetic

Use the whole-word result of rankcarry unchanged. On the partial reference adapt the shared-word calculation. With L=8^(ℓ−1) and nonzero residue r modulo L, the weight of complete L-blocks relative to uniform residue becomes

    L²/(nH) Σ_{e≡r, |e|<n} (n−|e|) floor((n−|e|)/L).

This follows by the same convexity argument with the new e probability. The diagonal component contributes its full mass to the bound. Average over interval lengths with their original probabilities. For r=0 the ideal characteristic is one. Otherwise the weight is affine between the breakpoints of [wordbases.py](wordbases.py) since the floors for e=r+kL and e=−(L−r+kL) jump only there. The checker bounds the average positive shortfall below g by ε using the smaller endpoint on each piece.

For suffix words take g=17/24 and ε=3·10⁻⁸, and for prefixes g=.759 and ε=0. The rankshared calculation with these constants gives at least 2.98 and 3.03 bits per rank respectively, including all k from 1 to ℓ−1. A whole word gives at least 3.11. The same prime-field Hölder bound over 44 rows applies, deleting omitted and basis words from the projection. For

    K = 44(4096−d) − 21504 − c

the sum of pivot ranks before division by 44 is at least K. By the checked geometry there are only 16 groups of each partial length 1,…,10. Thus at most 46080 pivots are partial. One may use the fourth-power exponent

    (3.11 K − .13 min(K,46080))/44

when K≥0. For K≥70048 this exceeds 3K/44, sufficient for the halfbands threshold.
