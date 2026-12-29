# L4 using two separate product marginals per cohort

This is a conditional honest-completeness estimate for original/Challenge.lean. It prices the exponential of all three Z₂ digit-plane energies separately on the original earlier selected law. The main comparison is the positive-Fourier replica bound of universal/mask.md. There is **no** retention of a T₁ donor relative to the other entries of X₂. The numerical reduction does not establish the group or matrix hypotheses on arbitrary inputs.

## Statement

Use either Full opening version with its original assumptions, earlier comparison costs, T₂ and binary comparisons, p₃≥1/40 and subsequent good events in terminal/{rayproof,shape4}.md. An earlier donor required by the chosen **opening** version still has to be supplied for that opening. The ordinary Full version needs none. Use Δ=1.5Π, x,P,B,r and J exactly as in shape4.md, using the actual exterior including the binary comparison cells. The replacement B₀ is not used. Fix d and one of the two J columns before seeing the setup.

| d | J ceiling at x*Bx+r/17≤24 | J ceiling at x*Bx+r/17≤23.65+ℓ |
|---:|---:|---:|
| 4 | 600 | 460 |
| 5 | 735 | 660 |
| 6 | 825 | 765 |

In the second option ℓ is any linear functional of the L₂ masks with coefficients fixed before that proposal and with .2625 times the squared coefficient norm ≤.1, in the notation of cash4.md. Zero is allowed. Require λ_max(PBP)≤5. Retain also the following earlier conditions.

* For each a=0,…,7 the 128 columns are p=(448+128a+l) mod 1024. For a=4 split into l<64 and l≥64. These nine pieces each have n=128 or 64 distinct positions with no row wrap. Choose two disjoint groups of d indices t≡a mod 8 of T₁ for that piece. Require on the good submeasure, separately per group, domination by 1.01 times the independent raw digit grid for those d products on the piece. This is needed before L₂ selection. It suffices to have the independent field projection on the words used in this piece alone. A full product uses 2048 words. The two halves of a wrapped product each use 1024 words. The grid cost for d≤6 is (2³²/q)^(2048d)<1.01. No group must be free after conditioning on the other group or on the rest of X₂. The choices are fixed in advance, or must have the stated marginal domination conditional on the choice. The actual price of reaching paths without this comparison is separate.
* At fixed X₂ let A map the 30 prospective L₂ masks to the 1024 raw response cells weighted by √wᵢ. Require the packed energy of X₂ ≤160000000 and ‖AᵀA‖≤400000000. These are pre-mask tests.

Then the joint probability of reaching X₄ with E₄≥25033103 under those conditions is <exp(−92), apart from earlier comparison exceptions. There is no test on the total energy of any Z₂ plane. The L3 admission condition and all later comparison requirements are unchanged. In particular, this is **not** an unrestricted L3 or L4 theorem.

From this directory run

    python3 -B middle.py
    python3 -B low.py
    python3 -B group4.py

The last calculation uses the numerical bounds of the first two and the scalar arithmetic of shape4.py. The proofs of the earlier comparisons are separate. All powers and inequalities for acceptance are checked with integers or fractions. Printed logarithms serve only to indicate slack.

## Reduction to independent cells at a summed mask

Fix an earlier good submeasure before L₂ selection. All subsequent implications from the actual later tests are used before this step, as in shape4.md. The selected L₂ passing mask is dominated by 1.01 times the fresh proposal at fixed X₂. Use the integer digit extensions of l3/earlier.md on the fresh proposal. For one of the first two planes with energy E and requested slope s>0, Hölder across the nine pieces bounds the expectation of exp(s E) by the product of the ninth roots of expectations for slope t=9s on each piece.

Each T₁ product starts at 15808+128t' in ordinary cells for index t'. Hence throughout a piece each chosen product occupies a fixed distinct L₂ row. On a Fourier mode of the response on that piece at fixed X₂, average the fresh masks first. Drop unchosen factors of modulus at most one. The two remaining group characteristics are real by sign symmetry. Cauchy–Schwarz over the earlier law bounds the absolute characteristic by 1.01 times the grid expectation of the square of the conditional characteristic of one group. This is nonnegative and equal to the characteristic of Y, where Y uses d independent grids, each acted on by a sum of two independent fresh masks. Each summed mask is common to the n cells of that grid. Conditional on the summed masks, cells are independent. This is the m=2 case of the replica comparison. Only the two separate group marginals were used.

If a real centered scalar digit score f has absolute Fourier series g, meaning ĝ(h)=|f̂(h)|, then the exponential of the sum of weighted g's dominates the absolute Fourier coefficients of the same exponential with f. This follows term by term by the exponential power series with nonnegative coefficients and the triangle inequality for convolution. The convergence is absolute on the finite group. Thus one may evaluate that latter majorant directly on Y. A single 1.01 density suffices after taking the ninth roots.

## Middle plane

Take f(x)=d₁(x)²−21.5 on ℤ/256. The absolute coefficient sum is <69. At one cell put Z=Σ wᵢ g(Yᵢ), so |Z|≤15456. Write U,V for its conditional first and second moments at fixed summed masks. For t>0 set

    R=(exp(15456t)−1−15456t)/15456².

By the power series the conditional exponential is ≤1+t|U|+RV. For each 1≤p≤n let Aₚ,Bₚ upper bound the p-norms over the summed masks of U,V. The price on the n independent cells after integrating the masks, excluding the mean 4816n, is at most

    1 + Σ_{p=1}^n binom(n,p) (t Aₚ+R Bₚ)^p.

This is the binomial expansion and Minkowski on each order separately. A single n-th norm for all orders gives much weaker values.

For s=k·10⁻⁶ the following numbers M verify a bound exp(s M) for the whole middle plane, before the two densities. Smaller positive slopes can use the same M by interpolation with zero.

| d | k=6 | 8 | 9 | 10 | 11 | 12 | 13 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 5424128 | 5486720 | 5517824 | 5548288 | 5577600 | 5713792 | 6604544 |
| 5 | 5163520 | 5188864 | 5208704 | 5233536 | 5260800 | 5289856 | 5318144 |
| 6 | 5048448 | 5054208 | 5059072 | 5067520 | 5078784 | 5094784 | 5114624 |

The script prices each piece by exp(nt times an integer per-cell allowance), using the two n values and rounding the integer upwards. Hence the total is 896 times the n=128 allowance plus 128 times the n=64 allowance.

### Conditional moment norms

Let G=.993612. The modulus of one uniform raw digit's characteristic at frequency y is ≤G^min(dist(y,256ℤ)²,192), checked in middle.py. For a frequency vector after the transpose of mask multiplication but before the transpose of packing, assign to each entry v the cost

    b(v)=min(dist(v,128ℤ)²,48).

Count it once on physical singleton slots and twice elsewhere. This lower bounds the total exponent after the transpose of packing. Indeed a pair v,w maps to v+w,v−w up to signs. If one reduced distance to 256ℤ has square ≥192 this alone suffices. Otherwise the half sum and difference of those representatives give representatives modulo 128 and the sum of squares identity applies. This argument handles aliases of every harmonic.

The script uses the distances h of frequencies to 128ℤ grouped as 1,2,3,≥4. The absolute masses of f are bounded by 26.43,6.82,3.17,32.34 respectively. The zero and 128 coefficients vanish. The script's single and pair functions bound, for one sum of two masks, the expectation of G to p times the weighted cost at one or two distinct output sites. The d independent summed masks therefore give p-norm bounds by raising these functions to d/p. Sum the single bounds against absolute amplitudes and weight 224 for Aₚ. For h≥3 one can use the common single-site bound at 3. For Bₚ use Fourier inversion of g² on the diagonal. The constant coefficient is ≤380, the coefficient at 128 is ≤20 and the remaining absolute sum ≤4800. Use the larger single-site bound among 1 and 2 for all nonexceptional frequencies. Off the diagonal sum the pair bounds against products of absolute amplitudes. The two total weights are 416 and 49760. This proves the formulas in bounds.

### One output site

Let the two independent masks be u,u'. On supports differing in 2j positions the summed mask has magnitude one there. Given the first support, at most binom(31,j) binom(97,j) second supports have this property. With the actual denominator 2⁹⁸ this gives single's first estimate, using the unweighted cost and replacing all distances ≥3 by 3 if requested.

For h=1 let T=G^(−p), q₀=.246, cᵢ=(T^i+T^(−i))/2. The squared sum cost before packing weights is exact at entries 0,±1,±2. Factor out G^(124p) for twice the 62 occupied mask positions. For a singleton each occupied position returns a factor T, and at a doubly occupied site averaging the sign cross term gives c₂. At a nonsingleton only the overlap correction c₄ is needed. The remaining factors are polynomials with nonnegative coefficients in the support indicators, using e.g. T^I=1+(T−1)I. By the inclusion bound of l3/shape.md they are dominated by independent Bernoulli(q₀) indicators. This gives

    G^(124p) [(1+q₀(T−1))² + q₀²T²(c₂−1)]³² [1+q₀²(c₄−1)]⁹⁶.

Another bound extends both supports to all choices of total size 62 while retaining denominator 2¹⁹⁶. A position of weight r has polynomial 1+2z G^(pr)+z²(1+G^(4pr))/2 by averaging signs. Take the degree-62 coefficient across 32 sites of weight one and 96 sites of weight two. The minimum of the valid bounds is used.

### Two output sites

Write the two harmonic distances as h≤l, where the label 4 means any distance ≥4. The two shifted copies of the summed mask run on edges of a displacement permutation. It splits into even cycles, including length two with the two orientations. Split the directed edges alternately into two perfect matchings. Cauchy–Schwarz gives the geometric mean of the two expectations using doubled edge exponents. Within each matching there are 64 disjoint pairs of sites and at most 32 edges with physical singleton weight one. For an upper bound take 32 edges of weight one and 32 of weight two. After extending to total support count 62 the permutation of these weights is immaterial.

At an edge of weight r write g₀(v)=G^(2pr b(v)). The four possible signed inputs have magnitudes h,h,l,l before signs. At degree j select j of the four, summing the sign-averaged g₀ of the signed sum. Negacyclic signs are absorbed by symmetry. For h+l≤4 these are the five coefficients B of pair in middle.py, by direct counting. For larger h+l the constant and degree one use the same rule with lower endpoints. If h≤2, the degree-two case with one choice on each side has distance at least l−h, and the double choice on the smaller side uses cost at 2h or zero. At degree three opposite signs in a double leave a single at the other frequency. Equal signs on the smaller side leave distance ≥max(0,l−2h). Charge the remaining cases by one per selection. For h≥3 charge degrees ≥2 by their full counts. Use the degree-62 coefficient over the 64 edges divided by 2¹⁹⁶. This is the second bound of pair.

For the small harmonics h+l≤4 improve early moment orders by a quadratic comparison. Fix the two supports and let Qₐ be the weighted sum of squared unaliased frequencies, using the actual relative signs on the two shifts. The capped exponent is at least Qₐ when h+l≤3 and at least .75Qₐ when h+l=4, since the magnitudes are ≤2(h+l). Take x as in pair with .0064≤−log G. Write Qₐ=εᵀAε on the 62 independent signs. With K=h²+l², one has

    ‖A‖≤4(h+l)²,     K≤Aᵢᵢ≤2K,
    tr A = 124K − h²s₁ − l²s₂,

where each s counts hits on a shifted singleton set over both supports. Indeed summing the two masks costs squared operator norm two, the shifted pair costs at most (h+l)², and the packing weight costs at most two. Each occupied site enters two distinct positions. For D=A−diag(A), tr D²≤(4(h+l)²−K) tr A and D≥−2KI. The exponential of −x εᵀDε is separately affine in the exponent, so sequential Gaussian replacement via cosh≤exp(square/2) bounds its expectation by det(I+2xD)^(−1/2). The determinant is finite since 4Kx<1. For u≥−4Kx, u−log(1+u)≤u²/(2(1−4Kx)) by integration. Hence including the diagonal gives exp(−y tr A) for

    y=x−(4(h+l)²−K)x²/(1−4Kx)>0.

Apply Hölder with weights h²/K,l²/K to the two singleton corrections and the inclusion lemma separately to each. This gives exp(−124Ky)(1+.246(exp(Ky)−1))⁶⁴ as used by the script.

## Low plane

Use low.py and put s=j·10⁻⁶. The checked bounds exp(s M) before densities are

| d | j | M |
|---:|---:|---:|
|4|30|4966093|
|5|37|4974143|
|6|45|4983344|

The translation by 8 argument of universal/mask.md applies to the exponential of d₀². Thus we need only its translated exponential on the replica grid mod 16. Conditional on the summed masks the one-cell law is uniform on an image subgroup. Put α=1+X in R=(ℤ/16)[X]/(X¹²⁸+1). Recall α¹²⁸=2 times a unit and the packed grid contains 2R. A summed mask of mod-two valuation r<128 generates α^r R, by lifting its unit modulo two. It follows that the cell subgroup contains 2α^r R, hence 4R. If at least one summed mask is nonzero modulo four but all vanish modulo two it still contains 8R.

Suppose some summed mask has r≤16. In the binary ring the parity output on any consecutive aligned 16-position interval is uniform. In fact if a functional supported there annihilates the output, its transpose under multiplication by this mask belongs to the kernel of packᵀ, whose elements are divisible by α³² as shown in terminal/column4.md. Transposed multiplication has the same α-valuation since inversion of X preserves this ideal. Therefore the functional is divisible by α¹⁶, impossible for a nonzero vector on that interval after shifting to the first 16 positions. Given the full parity, the next bits on any aligned 64-position interval are uniform. Indeed the subgroup contains 2α^r R, whose binary directions after dividing by two project onto that interval. An annihilator supported there would have to be divisible by α^(128−r). Given all residues modulo four, the remaining digits are independent uniform in their residue classes by 4R.

The squared means given the four residues are 24,21,20,21, and conditional variances are ≤576 by direct enumeration. The translation by 8 preserves these classes. For tilt twᵢ the centered log price within a class is at most 288(twᵢ)²/(1−128t/3), by expanding the exponential with centered magnitude ≤64 and k!≥2·3^(k−2) from k=2. Given parity the conditional means vary over intervals of length at most four and average to 22 or 21. Hoeffding and Hölder over the two 64-position intervals cost at most 4(twᵢ)². The parity means have range one and average to 21.5, giving another (twᵢ)² by Hölder over eight intervals. The total per cell is bounded by 4816t+300·416t².

If there is still a nonzero mask modulo two but none with r≤16, use just the 4R estimate with mean raised by 560 per cell. The probability is ≤2^(−13d). Indeed divisibility by α¹⁶=1+X¹⁶ modulo two requires the two supports to have identical parities in all 16 residue classes. Extend the nonnegative pair count to full supports and use character inversion on the 16 parities. A character of weight i selects 8i positions and its one-mask coefficient is [z³¹](1−z)^(8i)(1+z)^(128−8i). Sum its square over the characters, divide by 2^(196+16), then use independence across the d sums. The checker even allows r=16 in this bad count.

For 8R use mean ≤32 per coordinate and the Hoeffding constant 512 for squares in [0,64], an extra cost at most 2392t per cell. For all masks zero modulo four take the deterministic cap 14336, an increase of 9520 in the mean. These alternatives cost at most 2^(−98d) and 2^(−129d) respectively by support coincidence and full signed cancellation. Summing on n cells adds a multiplier at most 1.0001 to the original estimate, not its n-th power. The script checks both n and adds .0001 to the final log price after the nine pieces are combined.

## High plane

Let s≤87·10⁻⁶. The high-plane price is exp(450000s) before the selection density on the indicated pre-mask tests. Indeed tr AᵀA=224 times the X₂ energy, by summing the signed shifts. With V=.2625 use 42325h(z)²≤z²+27925 from Quadratic.lean and the directional mask bound of l3/shape.md. Introducing an auxiliary independent Gaussian gives the determinant det(I−2sV AᵀA/42325)^(−1/2) for the quadratic part as an upper bound. Interpolate the negative logarithm on the specified eigenvalue interval using the chord. With w=2·87·10⁻⁶ V·400000000/42325 the resulting log bound divided by s is at most

    [1024·224·27925 + V·224·160000000 (−log(1−w))/w] / 42325.

The ratio is increasing by its power series. This step needs no T₁ law.

## Combination in L4

Use the scalar argument of shape4.md including its centering identity and tangent at residual norm 47. The only changes to the lattice prices are the stated ceiling on J, the triple of energy prices and the leading term below. Use f=5. In the designated first frequency group write μ for the positive top eigenvalue. On μ>22, compression at most 5 gives μ≤x*Bx+r/17 as in rayproof.md. In the first option μ≤24 outright. In the second option μ>33 costs at most exp(−120) before the selection density, by the subgaussian price for ℓ and (33−23.65)²/.2>120. For every θ≥0 the expectation on the eligible exterior of exp(θ(μ−24)) in that option costs at most

    exp(−2θ) + exp(−.35θ+.05θ²)

before selection density. Use the two branches μ≤22 and μ>22, discarding all indicators after applying their implications. The coefficient of ℓ can be chosen zero wherever its pre-mask variance bound fails, retaining only paths on which the desired bound holds. As in cash4.md the indicator is not used to assert a subgaussian law conditional on selection.

At a lattice site with energy slope s and leading slope θ in shape4.md, take Hölder weights s·10⁶/k for the middle price, s·10⁶/j for the low price, .07 for the high price and the remaining weight h for the leading term. Use only nonnegative remaining weights and require h≥.15 for the linear option. The high tilt s/.07 is checked explicitly. In the first option the leading price is one. In the second option the sum above at θ/h raised to h is bounded by the sum of the two h-th powers. The checker minimizes the resulting deterministic price over step and k at each site. Each of the separate integrals is on the same submeasure. The first-pass and grid densities are each used at most once by Hölder. The binary grid may be integrated out wherever its data are dropped.

The remaining lattice tail, cap on μ>33 and common exceptional prices are those of rayproof.md and shape4.md. The branch for μ>33 is charged conservatively even in the first option. Both openings pass all six checks. The high, marginal and scalar tests are still unpriced. A low-rank input with fewer productive rows cannot be presumed to pass these tests.
