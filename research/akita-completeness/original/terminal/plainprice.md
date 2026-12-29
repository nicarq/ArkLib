# A spectral price with any number of exposed T₂ rows

Use the earlier moment of fewplane.md. Only the original prospective L3 tuple x must be fresh relative to the fixed exterior. This estimate covers arbitrary real G=AᵀA/10⁶ in dimension 1536, so in particular any number of mean substitutions among the T₂ cells. It has no hypothesis on a leading eigenvector. It does not establish the required image or opening comparisons, the later implication from a moment of a given size, or the law of the remaining spectral price.

Fix t from the table. Take Δ constant on each mask row, a=31∑ᵣ Δᵣ, C=G−Δ. Choose a leading real plane of C₊ with common eigenvalue λ, and let H be the remaining positive part, so C₊=λPPᵀ+H with P orthonormal and HP=0. The real convolution case has the requisite pairing by signed shift symmetry. For a general matrix the two leading eigenvalues can both be increased to their maximum. Take any positive f<1/(2βt), β=.2625. Put H₀=min(H,fI) spectrally and R=(H−fI)₊. Define

    b_f = [−log(1−2βtf)−2βtf]/(2f²),
    E_R = β(2√110 ‖R‖_F + 220 ‖R‖op).

For any L in the table, the following price bounds the log of Eₓ 1_D exp(t(xᵀGx−V₀)) with V₀ in millions,

    t(a−V₀)+M(t,L)+60t(λ−L)₊ + βt tr H + b_f ‖H₀‖²_F + t E_R.

The event D must retain the two prospective tests below. Their combined failure probability is less than exp(−108) conditional on the exterior, charged on a bounded event. All choices entering the tests, including Δ and f, must be made without seeing x. The minimum over L is valid with the same tests. This price can be exponentiated and integrated over the earlier subprobability with no independence from its other scores. When the opening price is kept, add any exterior upper bound on s₀(U+C₃−u₀)₊. The omitted indicators give no assertion conditional on admission.

| t | b₁₀ at most | L=21 | 22 | 23 | 23.5 | 24 | 25 | 26 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| .077 | .000569 | 1.907 | 2.208 | 2.636 | 2.929 | 3.305 | 4.467 | 6.581 |
| .086 | .000746 | 2.899 | 3.884 | 5.789 | 7.301 | 9.209 | 13.809 | 18.842 |
| .092 | .000884 | 4.611 | 7.422 | 11.906 | 14.497 | 17.183 | 22.667 | 28.197 |
| .098 | .001041 | 8.922 | 14.152 | 19.914 | 22.847 | 25.791 | 31.687 | 37.586 |
| .105 | .001251 | 17.006 | 23.267 | 29.581 | 32.741 | 35.901 | 42.221 | 48.541 |

For two donors at V₀=958, a≤970, λ≤23.5, ‖H‖op≤10, tr H≤229 and ‖H‖²_F≤158 give total log prices below 13.621 and 21.272 at .086 and .092. These are examples. The expression itself has no ceilings on a, λ or H. Run PYTHONPATH=../l3 python3 -B plainprice.py with the earlier scripts.

## A three-scalar form

In the convolution case take Δᵣ=1.75 times the physical energy of row r in millions, so tr C=0 exactly. Write W=‖C‖²_F−2λ². The 1534 remaining eigenvalues have sum −2λ and sum of squares W. Therefore

    tr H ≤ √(1534 W)/2−λ,     ‖H₀‖²_F≤W,     ‖H‖op≤√(W/2).

The last fact uses eigenvalue pairing. For unbounded W one can also use

    ‖R‖op≤(√(W/2)−f)₊,    ‖R‖_F≤(√W−√2 f)₊,

since each positive excess is at most the original eigenvalue times (1−f/√(W/2))₊. Thus the price can use just a, λ, W. It remains valid to relax W using a lower bound on λ while using an upper bound in the positive-part surcharge.

In particular at t=.086 choose f=13, b_f≤.000880. Then a≤970, λ≤23.5 and W≤320 imply a price less than 16.53 at V₀=958 even dropping −λ in the trace. For the 24 dense two-row diagnostics of fewplane.md the observed W interval was [262.69,293.60] rounded outward. This is an illustration of the criterion, without a probability claim.

## The two tests

First keep ‖Pᵀx‖²≤60. Gaussian linearization with the prospective proxy β in ../l3/shape.md gives log mgf at y equal to at most −log(1−2βy). Use y=1/(2β)−1/60. The cost is below exp(−108.5). Second keep xᵀRx≤β tr R+E_R. Indeed Gaussian linearization and diagonalization give, above the linear term, the bound

    u² β² ‖R‖²_F /(1−2uβ‖R‖op)

on the log mgf at u. Use u=√110/[β(‖R‖_F+2√110‖R‖op)] for nonzero R. Failure costs at most exp(−110). These two masses sum to less than exp(−108). On this event remove the excesses R and (λ−L)₊ before the remaining integral. The row shift adds exactly a by the fixed weights.

## Several scalar colex bounds

For each (p,z) in rates, uniformly in the field b in real dimension 1536,

    E exp(⟨b,x⟩) ≤ exp(z + p ‖b‖²/2).

Use (β,0) and the activities a₀=k/1000 at k=250,255,…,320 of envelope4.md. At one of these activities put s=(4k+1310)/10000 and P₀=a₀/(1+a₀). The checker verifies

    1+P₀(cosh u−1) ≤ exp(su²/2).

Indeed subtract the left side from the right, divide by u² and retain terms through degree 14 in u². From the term indexed by i=4 onward the coefficients are positive, by the comparison sⁱ(2i−1)!!>P₀ and its ratio test. For the retained polynomial translate its argument to j/16+v with j=0,…,255. On 0≤v≤1/16 take the lower contribution of each power. At the final translate all coefficients are positive, covering all larger arguments. The pinned-site increment is smaller and the absent site can be included with nonnegative cost. The envelope thus gives p=s+2/1230≤β and z=adj(a₀).

## The radial calculation

For a fixed unit direction y in the plane, set b=√(4tLr) P y. Applying one of the scalar bounds after Gaussian linearization of H₀ yields

    log E exp(⟨b,x⟩+t xᵀH₀x)
       ≤ z+p‖b‖²/2+βt tr H₀+b_f ‖H₀‖²_F.

Here H₀P=0 makes the cross term vanish. The two residual terms follow from the log determinant series using p≤β and eigenvalues at most f. Integrating over a standard Gaussian in two dimensions gives the desired leading square, with radial variable r of density exp(−r). After the common residual terms have been removed, each linear majorant in the log integrand is z+(2tLp−1)r.

For 4tLrp²≥60 one can instead shorten b to length √60/p in the preceding integral. The retained first test pays the difference in the exponent by Cauchy. The resulting log integrand is bounded by

    z−60/(2p)+2√(60tLr)−r.

On each interval of width 3 from 0 to 240 take a single one of the linear bounds or the tangent line at the midpoint to the square-root expression, the latter only if its condition holds at the left endpoint. The code chooses the smallest midpoint score, then uses the trapezoid upper bound for that one exponential of a line. It does not interpolate a pointwise minimum by its endpoints. Above 240 the tangent at 240 has negative slope. Integrate the entire upper exponential there. All logarithms in M are rounded up to thousandths.
