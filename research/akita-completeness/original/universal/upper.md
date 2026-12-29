# Retaining a formal quotient with a small projection defect

The first argument applies to any collection of adjustable slots. The application is to [repeated packets](repeated.md), where the setup, query and nonce law are unchanged. The purpose is to retain the L1 high quotient during a joint change of T₁ readings. A projection defect need not cost a factor of q per word if the affected columns can be bounded directly.

Use D=2048, q=2³²−99 and R=F_q[X]/(Xᴰ+1). Write red for reduction to degree below D. All polynomials in a homogeneous calculation are padded to the indicated degree, so a missing leading term counts as a root at infinity. See [upper.py](upper.py) for the arithmetic.

## A projection for any adjustable slots

Suppose a subspace of setup changes gives arbitrary polynomials uᵢ of degree <D, changing one T₁ product by Σ red(uᵢsᵢ) and its contribution to the high product with Z₁ by the upper coefficients of

    F = Σ uᵢ wᵢ,     wᵢ = red(m sᵢ),

where m is a unit and other required readings are preserved. All statements here are about achievable changes. An additional reading may be restored separately by directions which preserve these effects.

If the nonzero wᵢ have common homogeneous divisor G of degree d (their gcd in degree D−1), the image of F is exactly the degree 2D−2 multiples of G. To see this pass to the algebraic closure, divide by G and choose two coprime linear combinations of the residual forms. Having chosen the first nonzero combination, avoid its finitely many roots with the second, possible over the infinite field. The two spaces of multiples by degree D−1 forms have intersection the multiples of their product. Counting dimensions gives the entire target space of dimension 2D−1−d. The constant residual case follows directly. Rank is unchanged by scalar extension.

With a prescribed change to the T₁ product, red F is prescribed by multiplication by m. Write F=b+(1+Xᴰ)h with b this reduced reading and h of degree ≤D−2. If d<1024, G has no common factor with 1+Xᴰ by the two CRT degrees, including no root in common at infinity. Hence G imposes d surjective linear conditions on h. Equivalently one may multiply a homogeneous degree D−2 form by the homogenization of 1+Xᴰ modulo G. The kernel consists precisely of the multiples of G.

When d≤127 these d conditions can be solved using positions of h in the following chunks alone.

* If G has no root at infinity, take the first d coefficients. A polynomial of degree <d divisible by the finite G must vanish.
* If G has no root at zero, reverse coordinates and take the last d coefficients, all in the last 128-word chunk since coefficient D−1 is always zero.
* If both are roots, first use the final coefficients for the order at infinity and then the initial coefficients for the remaining finite divisor.

Thus one can retain the actual quotient outside those chunks. In particular subtracting the known upper part of the masked T₁ products, with either sign convention, gives the same rank conclusion. Each omitted chunk corresponds to eight 128-word digit cells. No probability is assigned to their unknown values here.

## Directions at the repeated packet

Use [the lift](lift.md) through its projection on the eleven Y and the boundary 65. With Sᵢ the suffix of X₁ in that note, use indices i=25,…,55,61,63. Change setup by Rⱼ−Rₚ with j=i+8 and p in [75,86) congruent to j modulo 11. Each change includes its exterior compensation. The low products and two low B₁ slices remain fixed. Both halves of V remain fixed separately. In the second half of row 109 the contribution at j+120 is Sᵢ and that at p+120 vanishes. The first-half contributions cancel. All other rows are a sum of period-30 and half-periodic terms of period 11, so their effects on the **formal** product with Z₁ cancel as well. This gives the preceding model with sᵢ=Sᵢ up to a common sign and m the expanded mask of row 109. It is a unit since it has 31 nonzero signs and is short. D₁ is still to be restored independently. The last two B₁ formal products can be treated as in lift.md.

Fix the input, query and a passing root proposal. Use a prospective L1 tuple independent of setup. For the gcd of these wᵢ, count all zero as excessive defect. Under this law the following are sufficient prices.

| Condition | Upper bound |
|---|---:|
| d>127 | 2⁻¹⁶³ |
| d≥1 with d≤127 | 2⁻²⁶ |
| Roots at both zero and infinity with d≤127 | 2⁻⁵⁷ |

In applying the latter two prices one may conservatively classify defective cases by the larger events used below. They have to be **multiplied by** an adequate estimate on those histories. Only the first price is small enough to simply add to the budget. Use the L1 first-passing comparison when returning to selected proposals.

## Random bits and a polynomial record

Condition on nonzero common T₀ product t, losing probability q⁻ᴰ. All eight B₀ slices give the same reduced polynomial y of length 256, uniform conditional on t. Indeed some coefficient slot of its T₀ digit stream is a unit modulo X²⁵⁶+1 by shortness and the two degree-128 factors. Arbitrary setup increments can be corrected for t beyond slot 1408. Also the first 32 setup slots stay free after conditioning on y. Preserve their sums by residue modulo eleven with corrections in [32,1408) and correct t outside. These are statements about an earlier marginal used for pricing a bad event. The final changes above keep the actual first witness fixed.

Extend the 256 field words of −y to independent 32-bit strings at density ρ²⁵⁶, ρ=2³²/q. Write a₀,…,a₃₁ for their binary planes, polynomials of degree <256. Put Y=X²⁵⁶ in this section only. The bit stream starts at suffix offset 24D+1536. Ignoring its overall sign, for j=0,…,30 the w₂₅₊ⱼ therefore have the form

    red(p aⱼ + b aⱼ₊₁),
    p=red(m(1+Y+⋯+Y⁵)),     b=red(m(Y⁶+Y⁷)).

First take masks for which at least one of p,b has degree >D−256. We show that, provided the first displayed form does not vanish, a common divisor of degree ≥r (1≤r≤10) costs at most

    (D−1)ʳ · 2^(−29r).

The first form vanishes only if both initial planes vanish, with probability 2⁻⁵¹², since m is a unit and their coefficients occupy disjoint positions. Fix the first form. Choose any r of its projective roots, with multiplicity. Conditions on the other forms include the 29 successive tests using pairs (a₂,a₃),…,(a₂₉,a₃₀),(a₃₀,a₃₁). In this list the indices of the first arguments are 2 through 30. We use divisibility by their chosen homogeneous degree-r factor over the algebraic closure.

Let L and N be the two maps from a plane to the r coordinates of this test. If L+zN has rank r over the algebraic closure with an indeterminate z, the bidiagonal tests have full joint rank 29r. A left relation would give a polynomial vector in the kernel of Lᵀ+zNᵀ by taking successive multipliers as coefficients. On binary inputs each pivot costs at least one bit even if the equations use an extension field.

To prove the rank consider v=p+zb. It has a nonzero coefficient at D−k for some k=16,32,…,240 by the stride-16 mask. Write fₕ=red(Xʰv) for h divisible by 16. Its degree is at most D−16. The two sixteen-position windows starting at k−16 and k give ordinary multiples of fₖ₋₁₆ and fₖ by polynomials of degree ≤15. They satisfy

    fₖ = X¹⁶ fₖ₋₁₆ − v[D−k](1+Xᴰ).

The first has a nonzero term of degree D−16. At finite points their only possible common roots are roots of 1+Xᴰ. For a degree-r factor defined over F_q with r<1024 these cannot occur. For the root selection over the algebraic closure one must also handle larger irreducible factors. In this case fₖ₋₁₆ itself is nonzero at **every** root of 1+Xᴰ. Indeed v is nonzero there over the rational function field, since m is a unit and Y⁶+Y⁷ is nonzero there. The two forms thus have no common root on the chosen divisor. A generic combination is a unit at all its points and multiplication by degree-15 forms is onto the r-dimensional test by the same dimension count as above.

For one finite nonzero root a sharper price per test is 3/8. One of the sixteen-position windows for p or b has nonzero evaluation and supplies at least three nonzero independent binary weights. A sum of two such weights has at most one double atom. After adding the third, each atom has mass ≤3/8. Order the tests forward if using the second argument and backward if using the first. For zero or infinity use 1/2 per test, and for both together use the rank-two test. This bounds the chance of any root by 2⁻⁵¹²+2·2⁻²⁹+2047(3/8)²⁹, and of both endpoints by 2⁻⁵¹²+2⁻⁵⁸.

## Masks with a missing last block

It remains to treat deg p, deg b≤D−256. Write m=Σᵢ Yⁱ mᵢ, 0≤i<8, with mᵢ supported on powers 0,16,…,240. Let s=p+b. Its last block is Σ mᵢ and b's last block is m₀+m₁. These must be constants S,C respectively, with S odd. The probability under the original 129-bit L1 proposal is below 2⁻³⁸. Count all weight-31 masks for an upper bound. In each of the fifteen nonconstant residue classes the first two and last six signs must separately have sum zero. With Bₖ(x)=Σ_{i even} binom(k,i)binom(i,i/2)xⁱ the count is the coefficient of x³¹ in (1+2x)⁸(B₂B₆)¹⁵, divided by 2¹²⁹ for the price. This upper bound does not require uniform support after truncation.

There is now no wrap in the plane multiplications. Divide out the homogeneous gcd G₀ of p,b in degree D−256. Its roots cannot include infinity since the leading coefficient of s is S. The preceding 29-test proof applies to the remaining forms, now simply by multiplication by the coprime residual pair on arbitrary 256-letter planes. It bounds the extra gcd degree ≥10 and the presence of any extra endpoint roots. In particular the price for both endpoints still works if G₀ has neither endpoint.

In fact G₀ divides a special degree-256 polynomial with nonzero constant term. Direct expansion gives

    2Y² b + (1−Y²)s = (1+Xᴰ)[(2m₀−S)+(2C−S)Y].

Here m₀ has degree ≤240, and 2C−S and 2m₀(0)−S are odd and nonzero modulo q. Also b is a unit modulo 1+Xᴰ by its definition. Thus the factor in brackets is a multiple of G₀ and neither endpoint is present. The script checks the identity on all 128 mask basis elements with the full last blocks in place of S,C before specialization.

## Removing large shared factors by the first compression

Write v for the first formal degree-128 compression of the B₀ binary stream. Only the first 32 big setup slots are used. Its multipliers include 64 independent binary polynomials of length 128 on the bit grid, two for each plane. Use the same gcd count on these polynomials. If the first two vanish pay 2⁻²⁵⁶. Otherwise choose one nonzero seed and test the other 62 independent polynomials. For h=1,2,3 a gcd degree at least h costs at most 127ʰ·2^(−62h). Indeed a fixed degree-h factor imposes h independent equations on a length-128 polynomial. Thus we can drop defect ≥3 at this price. For defect l≤2 the uniform formal comparison costs qˡ by the dimension formula for multiples above. Its integrated density on retained leaves is less than 1.001.

On this formal grid red v and the 127 nontrivial high coefficients are independent uniform field words. The high part begins at 60D+1536 in the suffix. Position 61 starts with its planes 4,…,9 followed by plane 10 and padding. In each plane the last letter is zero. The zero E₀ gives a zero D₀ stream and a zero second input to compression. The bit expansion of −red v begins at 62D+256. Thus S₆₃ consists of planes 14 through 29 of those 128 words, with all 2048 bits independent after the 32-bit extension. For the high words extend to the centered 32-bit grid and dominate the top digit by an independent uniform choice of its five possible values as in [repeated.md](repeated.md). The combined density is ρ²⁵⁵(5/4)¹²⁷<2⁴².

Fix a monic divisor g of G₀ of degree l≥119. For g to divide w₆₃ costs at most 2⁻ˡ by invertibility of m and the l quotient equations. For w₆₁ the first l coordinates have a useful triangular form. Indeed (1−Y)s=2m−S(1+Xᴰ), so m=(S/2)(1+Xᴰ) modulo g. For i<l,

    red(Xⁱm) = (1+Xᴰ)((S/2)Xⁱ−hᵢ)   modulo g,     deg hᵢ<i.

Here hᵢ is the wrap polynomial in the actual reduction. These columns are independent since S≠0 and 1+Xᴰ is invertible modulo g. For l≤256, all but at most two of these positions have independent radix-8 digits. The additional cost is at most 2^(−3l+6). Summing over at most 2²⁵⁶ monic divisors and including the density gives at most 2^(256+42+6−4·119) before the 1.001 factor. This estimate only concerns the part coming from G₀. Together with extra degree ≤9, any remaining degree is ≤118+9=127.

All exceptional prices above are computed from earlier marginals. Returning to the actual setup, use the first-witness observation in [repeated.md](repeated.md), on which the relevant multipliers are fixed. Expose neither an independent copy of that setup nor a new challenge. The lifting implication on a qualifying leaf concerns all possible increments and so also holds after freezing attainable values of the retained linear readings. A separate D₁ correction, the low-plane prices for the omitted chunks, and the remaining L3 opening, high-plane and T₂ estimates are further obligations.
