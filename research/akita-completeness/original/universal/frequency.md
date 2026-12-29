# Integrated five-mask price for periodic T₁

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Use the arrangement and conditional comparisons of repeat.md with g=64 and ρ₁≤1.01. Require the **same** five selected L2 masks for the moment estimate of every side. There is no restriction on their actual values. In the periodic geometry rows 24,…,28 of X₂ work since [1536,1856) in big slots lies inside [1516,1860), the region from T₁ indices 66,…,108. This choice imposes no comparison condition on the other masks. Fixing the S₂ suffix remains a requirement of this proof. The proof works for nonperiodic arrangements satisfying the same independence and sharing conditions.

For the following limits the joint probability of reaching L3, satisfying the comparison hypotheses, opening, high-plane and T₂ conditions, and exhausting is bounded by ε plus the stated term. The extra ε is the earlier donor exception from repeat.md.

    A = limit on oⱼ+Hⱼ (j<240)   B = limit on Hⱼ (j≥240)      term
               6000                       800                 2⁻¹³⁸
               5800                       700                 2⁻¹⁴²
               5500                       500                 2⁻¹⁴³

The three rows are alternatives, each chosen before seeing the masks. All prospective colex L2 masks have been priced. No uncharged event for failing an autocorrelation or moment test remains. The costs are for the original coefficient experiment conditional on the indicated hypotheses in the joint-event sense, with no lower bound on the probability of meeting the hypotheses. Run frequency.py as for repeat.py.

## Covariances with few parameters

Use the notation of masks5.py in repeat.md. Each of the five length-128 masks has 31 signs. Before the transpose of packing, output i gives a signed permutation of each mask. For i,j let N be the total support overlap, and nᵢ the number of active positions on packing singletons [0,16) and [64,80). Write

    eᵢ=310−nᵢ,   s=nᵢ+nⱼ,   q=620−s,   c=|⟨vᵢ,vⱼ⟩|,   r=max(155,310−s).

Indeed PPᵀ is diagonal, one on the singletons and two elsewhere, so ‖vᵢ‖²=eᵢ. Hence eᵢ,eⱼ≥r and c≤min(2N,q/2). At displacement 64 the two orientations cancel and c=0 because the singleton pattern is invariant under this shift.

Require N≤134 at displacement 64 and N≤112 elsewhere except zero. The cycle calculation of l3/earlier.md for the unsigned overlap applies with m=5 and moment radii 13,14 respectively. Each cost is below 2⁻¹⁵¹. Opposite displacements have identical overlap. The union is bounded by 64·2⁻¹⁵¹ under the fresh proposal law.

We give details of the scalar bounds checked in constants and bound. Normalize Fourier coefficients as in repeat.md. For frequencies k viewed modulo 256 use the residue distance d(k) to 128ℤ. The low classes have d(k)=1,…,7, with a true representative ±d(k) and an alias shifted by 128. The remaining classes apart from 0 and 128 are called high here. Recall G=.993612, g=.99348. For the characteristic factor of a centered raw digit, its absolute value at any frequency with residue distance t≤14 is ≤G^(t²). This follows from the cap of l3/earlier.md up to eight, the checked interval up to 14 for true representatives, and the bound ≤1/15 within 14 of 128. For a true frequency of magnitude at most four its real value is also ≥g^(t²).

For a high frequency on output i there are 155−N locations before the transpose of packing on which it acts alone. Each such singleton costs at most .64. If it occurs in a pair, the product of the two factors at the sum and difference with **any** other frequency has modulus ≤.64² by direct enumeration. Absolute values permit the frequencies to be reduced modulo 256 and reflected. For the enumeration in constants, a first frequency outside [8,120] reflects to that interval. A second above 128 reflects to below 128, and 128 is equivalent to zero after shifting the first frequency by 128 and reflecting it. This gives a total cost ≤.64^(155−N), or .64^155 for a marginal. It bounds all covariance terms having a high frequency, with the extra product-of-marginals bound, by

    112² (416·.64²¹ + 49760·.64⁴³ + 50176·.64¹⁵⁵) < 500

after summing the ordered pairs with their weights.

Each vᵢ has an odd entry per mask since an odd number of active positions cannot be partitioned entirely into doubly occupied pairs. Frequency 128 alone therefore has zero characteristic. An alias of magnitude 1 through 7 costs at most (1/15)⁵ in a marginal. The checked mean and diagonal second-moment bounds are the following functions of x=G^e,

    m(e)=43+2(13.054x+3.328x⁴+56x⁹)+112(5⁻⁵+.64¹⁵⁵),
    v(e)=756.5+2(125x+232x⁴+125x⁹+4230x¹⁶)+8460·.64¹⁵⁵.

Here m uses the true harmonics through seven, with a separate alias and high charge. The diagonal uses both true and alias amplitudes, using the residue distances just established. The coefficient totals use absolute values and reflection. As i rotates, each active site visits the 32 singleton positions once each, eight of each residue modulo four. Thus nᵢ has mean 155/4 even with weights wᵢ or wᵢ². Apply the convex chord on 155≤e≤310. This gives conditional mean of W at most 10800 and total weighted diagonal variance at most 337000.

For an ordered pair i≠j let X(s,c) be the covariance upper bound returned by bound(s,c) divided by D. Here is the derivation for the remaining frequencies. Frequencies zero contribute nothing to covariances. For two 128's the cost is 1/4. With one 128 and one alias of residue k, charge twice the alias amplitude times G^(k²r), accounting for both orders, both signs and the amplitude 1/2 at 128. With one 128 and one true low harmonic the five odd entries give the factor 15⁻⁵. Similarly in the first-harmonic pair with exactly one alias the joint and marginal products each cost at most 15⁻⁵. The full allowance .001 covers these two types by the checks in constants, using 8·13.054·.161 for the sum of amplitudes in the latter case.

For the two true first harmonics use the covariance cancellation from repeat.md. The signed costs for equal and opposite signs together are at most

    G^(q−2c)−g^q + G^q−g^(q+2c).

This follows by taking the larger endpoint difference of the two real positive intervals for each sign. For two first aliases use the sum of the separate bounds. Both are multiplied by twice the square of the corresponding amplitude.

For the other pairs of residues 1≤i′≤j′≤7 set k=i′²q+(j′²−i′²)r and a=max(16,(i′+j′)²). The sum of the two marginal squared-frequency costs is at least k. For either relative sign the squared norm before capping is bounded below by k±2i′j′c, ordering signs by the actual dot product. For a raw frequency y with |y|≤2(i′+j′)≤28, with or without an additional multiple of 128, its capped cost is at least 16y²/a. Thus use the sum of

    G^floor(16 max(0,k±2i′j′c)/a) + G^k

over the two relative signs. The code sums using combined amplitudes for true frequencies and aliases, and multiplicities for sign and order. This is uniform in both translations. Powers are rounded outward in units of 10⁻¹².

At displacement 64 the total extra cost is below 4000 since X(s,0) increases with s and the ordered weights sum to 416. Hence on the overlap event

    Var W ≤ 346000 + Σ_{i,j} wᵢwⱼ X(s,c),

where the sum omits displacements zero and 64. All variance bounds are valid at fixed extra donors by the disjointness hypotheses of repeat.md.

## Averaging a convex price

Take μ=10800. For increasing V ceilings the function prices computes a certified cost 2⁻ᵇ by repeat.py using different clipping thresholds and tilts. Changing CLIP only changes the cutoff on first-plane energy in l3/earlier.md. The tangent proof and all-even comparison are unchanged and propagate.mix checks positivity of the frequency masses each time. The tilt and threshold depend on the estimated variance from the actual five masks alone. At a variance beyond all ceilings use probability one and cover the mask grade directly. In particular this fallback does not require domination of an unbounded product of prices by one.

The function envelope makes a convex nondecreasing majorant J on the full half line. At each left endpoint use the price of the following interval, put one at the final endpoint, and raise values successively to make the secant slopes nondecreasing. Interpolate and extend the last secant. Every grade price is then bounded by J of the variance upper estimate. The values in the script are in units of 2⁻²⁰⁰. The weighted sum of the remaining ordered pairs is ≤49760. Jensen with weights proportional to wᵢwⱼ therefore bounds J of the estimate by their weighted average of

    J(346000 + ceil(49760 X(s,c))).

One displacement at a time suffices for the expectation of this expression, without any maximization of correlations over the mask. All summands are nonnegative so the overlap indicator can be dropped after the majorization in the next step.

## A transfer calculation for one pair

Let δ=j−i modulo 128, reversing order if necessary to use δ=1,…,63. Rotate the prospective masks with the first output. For one mask let yₖ be the support indicator at position k before transpose packing and tₖ the indicator of packing singletons. The contribution to s is Σₖ(tₖ+tₖ₊δ)yₖ and the signed contribution to the dot product is a sum of signed edge products on k−δ,k with weight 2−tₖ. Signs on a broken cycle are independent along its edges. On a full cycle the negacyclic signs cancel with an overall product −1, since δ/gcd(δ,128) is odd. For either choice of the external sign, averaging a positive exponential gives at most the product of the coshes, as in earlier.md. Each cycle length is even. Extend the support sum to the whole shell but divide by the actual prefix size 2⁹⁸. For parameters a,b≥0 this gives

    E 2^(a c+b s) ≤ 2 M(a,b).

For each δ, the one-mask coefficient of z³¹ in the sum over supports is formed using vertex factors z^yₖ 2^(b(tₖ+tₖ₊δ)yₖ) and edge factors cosh(log(2) a(2−tₖ))^(yₖ₋δ yₖ). Divide by 2⁹⁸, raise to the fifth power and maximize over δ to get M. The factor two handles the two possible signs of the full sum, including the shared sign across the five masks. The rotation does not need to preserve the original colex support law since the positive sum was extended first.

In mgf the two states are the previous vertex bit. For a new zero add the two previous polynomials. For a new one weight the previous one by the edge factor before adding, multiply by the vertex factor and shift by one degree. Sum over agreeing initial and final states, then convolve cycles. The code uses upward-rounded integers at scale T=2⁶⁰. For 2^(n/20) it finds the floor at this scale by an exact twentieth-power comparison and adds one for upper bounds.

Finally write the triples in tilts as (20a,20b,h). The function cap computes a rounded-down lower estimate at scale T of

    Σ_triples 2^(a c+b s) / (2^(h+1) M(a,b)).

Its expectation divided by T is at most Σ2⁻ʰ≤1. For every 0≤s≤310 and 0≤c≤min(224,(620−s)/2) compare the Jensen summand directly to cap/T times a common multiplier. This covers all allowed pairs by Cauchy and c≤2N. The maximum multiplier H is rounded up at scale 2²⁰⁰. Thus the expected grade price on the overlap event is ≤H, before the first-passing and comparison densities. The final bound excluding the donor exception is

    1.001 (2⁻¹⁴⁸+512·2⁻¹⁶⁰) + .975⁴⁰⁹⁶
      + 1.01² (1.001 H + 64·2⁻¹⁵¹).

The logarithms in the printed output are for reading convenience only. All three final checks use exact integers or rationals.
