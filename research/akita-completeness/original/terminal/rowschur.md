# The original split exterior via rowwise Gaussian replacement

Use the split of onerow.md with the original two partial rows, the admission, 64-product and binary comparisons there, and the test U+Δ+229712 B≤1166000 on the event. Keep the other 236 T₂ products as realized. No tile cover or independence of these 236 products from X₂ is required. As in splitprice.md this is a direct calculation of the eight classes, with different tilts for each.

Use the split exterior trace comparison on the earlier submeasure,

    E 1_good exp(.096(a−1090)) ≤ exp(13.51),
    a = 54.25 E_X / 10⁶.

For a single nonzero native block repeated 1024 times see extprice.md, with its pre-mask E₂≤180 million, ‖A₂ᵀA₂‖≤800 million and its joint exclusions. Here E_X includes the 512 packed means and the comparison binary cells. Keep the 64-product and binary density factors outside this average. A marginal exclusion can be subtracted as a bounded-event price only on the law where it is proved. If it uses the integrated donor values use its marginal submeasure on the retained exterior when dropping the other indicators.

## Shape requirements and conclusion

Use G=AᵀA/10⁶ on the split exterior as in onerow.md. If row j has energy Eⱼ subtract 1.75 Eⱼ/10⁶ times the identity on that mask row to get C. The fixed-weight charge is exactly a. Choose an orthonormal leading conjugate plane P for C of eigenvalue λ, invariant under the simultaneous signed shift by four. Write

    R=C−λPPᵀ,     D=direct sum over j of (−Rⱼⱼ)₊,     V=R+D.

The subscripts jj denote entire diagonal mask blocks. Write Qⱼ for the orthogonal coordinate projections onto these blocks. The following tests are sufficient.

    λ≤23,   tr V≤86,   tr V²≤348,   λmax V≤3.9,
    ‖PᵀDP‖≤.107,   ‖DP‖≤.16.

On unit plane directions z=P e require ∑ zᵢ⁴≤.00125 and max zᵢ²≤.0025. For each of the two residue classes 126 and 127 mod 128 the sum of projector diagonals must be at least .015, and their combined sum at most .0316.

| j | tr Vⱼⱼ ≤ | ‖Vⱼⱼ‖ ≤ | tr (V²)ⱼⱼ ≤ | ‖Qⱼ P‖² ≤ |
|---:|---:|---:|---:|---:|
| 10 | 2.7 | .41 | 6.7 | .141 |
| 11 | 2.5 | .72 | 3.1 | .045 |

Then the joint probability under these conditions of reaching X₄ with E₄≥25,033,103 is below exp(−92.36), apart from the externally charged comparison and trace exclusions. Run rowschur.py after the dependencies of splitprice.md. The statement does not price the frequency of the shape tests or of the projection and pre-mask hypotheses. If replacing the λ test by an average, add 51(λ−23)₊ to a inside the trace comparison. No independence of that excess from the trace may be assumed.

## Why only the diagonal blocks need clipping

At a fixed linear field b suppose each independent row measure, possibly restricted on one marked row, satisfies

    E exp((bⱼ+u)ᵀxⱼ) ≤ exp(kⱼ + mⱼᵀu + sⱼ‖u‖²/2)

for every u. For any t>0 with I−2t S¹ᐟ² V S¹ᐟ² positive definite, where S has blocks sⱼ I, we obtain

    E exp(bᵀx+t xᵀR x)
       ≤ exp(∑ kⱼ) E exp(t gᵀVg),      g∼N(m,S).

Indeed increase R to V, preserving nonnegativity of every integrand. Freeze all other rows including any already replaced by Gaussians. The remaining quadratic on row j is positive semidefinite since Vⱼⱼ=(Rⱼⱼ)₊. Linearize just that square by an independent Gaussian and apply the row bound with u incorporating its cross terms. This replaces the tilted row by the Gaussian linear moment, and reversing the linearization gives the required one-row substitution. Iterate by Tonelli. An event involving two rows must first be covered by separate single-row events. No lower eigenvalue cutoff is needed.

## Common grade

Retain the clip ‖Pᵀx‖²≤51 of fewangle.md at prospective cost below exp(−108). Apply Gaussian linearization of the plane and its radial tail as there. At squared field length b≤1140 take the field √b z and the linear envelopes of fewangle.md with a common activity h. Use their values as kⱼ, their gradients as mⱼ and s=.283 for every sⱼ. Write p=h/(1+h), H=1/(4(1−h²))+2/1230, k=(H+p)/2 and

    r²=(H−p)²/4+.0316 k².

At ordinary sites the derivative divided by the argument lies between p and H. The upper bound is the Hessian estimate in envelope4.md. For the lower one use sinh(u)/u≥1+u²/6 and cosh u−1≤2u²/3 when u²≤3, together with p≤1/4. The positive-part correction is nondecreasing in the absolute argument. At pinned and absent sites use [0,H]. Therefore ‖m−k√b z‖≤r√b. The constants are verified for the slightly larger maximum coordinate in this note. For the envelope values use the same angular subtraction, quartic bound and normalization as fewangle.md at zero residual tilt.

Set f=3.9, w=2stf, ℓ=.107, h₀=.16. Gaussian integration of the substituted rows costs the following beyond the envelope values,

    st·86 + 348(−log(1−w)−w)/(2f²) + t b d,
    d=k²ℓ + 2krh₀ + f r² + 2st(kh₀+fr)²/(1−w).

The determinant bound follows by spectral calculus. For the translation put J=V(I−2stV)⁻¹=V+2st V²(I−2stV)⁻¹. Its maximum eigenvalue is ≤f/(1−w), and ‖JP‖≤h₀/(1−w) directly. The plane bound is ‖PᵀJP‖≤ℓ+2st h₀²/(1−w) by the expansion. Hence mᵀJm/b≤k²(ℓ+2st h₀²/(1−w))+2krh₀/(1−w)+fr²/(1−w), exactly d. The determinant series bound for negative eigenvalues follows from −log(1+x)+x≤x²/2 at x≥0. Use this replacement in the same angular and radial quadrature of fewangle.md.

## Marked grades

Use the single-row Hölder weights of splitprice.md, denoting the inflation by η=γ/(1−γ) and the probability bound by exp(−r₀). At each scalar rate (p,z₀) of plainprice.md take the linear field b in the plane. Set S=p(I+ηQⱼ). The row proxy gives total envelope z₀−γr₀+bᵀSb/2 and center Sb. Apply the row substitution. The resulting determinant is det(I−2t S¹ᐟ² V S¹ᐟ²)⁻¹ᐟ² and the linear exponent, including bᵀSb/2, is bᵀ(S⁻¹−2tV)⁻¹b/2. Here p>0 for all used rates.

Put β=.2625, x=2βt, r=1−xf and denote the marked bounds by h,v,q,α in table order. Set

    u = 1−η(xv+x²q/(2r)) > 0.

With L=(I−2ptV)⁻¹ the determinant factors as det(L⁻¹) det(I−ηQⱼ(L−I)Qⱼ). The second matrix is at least uI by L−I=2ptV+(2pt)²VLV, positivity of Vⱼⱼ and ‖(V²)ⱼⱼ‖≤q/2 by pairing. These tests imply the required positive definiteness by the rank update on S⁻¹. The first log cost is at most βt·86 + 348 b_f from plainprice.md. For the second, the compressed update is PSD by that same expansion and has trace ≤η(xh+x²q/r), so its cost is ≤η(xh+x²q/r)/(2u).

The inverse in the linear exponent is p times L plus the rank correction pη L Qⱼ (I−ηQⱼ(L−I)Qⱼ)⁻¹ Qⱼ L. Use ‖PᵀLP‖≤1+xℓ+(xh₀)²/r and ‖QⱼLP‖≤√α+xh₀/r. Thus multiply p in the radial integral of plainprice.md by

    1+xℓ+(xh₀)²/r + η(√α+xh₀/r)²/u.

Use the same clip 51. Sum the two marked probabilities. No condition on individual support after selection is invoked.

## Scalar assembly

In grades 8 through 1 respectively take steps 104,80,76,76,74,70,66,60. In grade 8 use the combined test of splitprice.md with rates 37 and 31 for rows 10 and 11. In grade 7 take γ=.57 and .76 respectively. At grades 6 through 1 use .62,.64,.66,.68,.72,.75 on either row. As in splitprice.md remove the old grade interpolation in scalar(), then use the actual t in millions, which is ≤.096 throughout. The trace moment contributes at most 13.51 t/.096 by Hölder from zero. The grade rates are bounded below by 93.70,92.70,97.20,100,103,106,110,113. Add the endpoint charge of onerow.md and 40 exp(−108) once.
