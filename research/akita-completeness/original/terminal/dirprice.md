# Individual real-direction moments for the eleven donors

Use the prospective and grid comparisons of energyS.md with the mask overlap exclusion of ../l3/earlier.md, the occupancy exclusion in high4.md and the private-tap replacement of finnermask.md. No pre-L2 spectrum, unsigned cycle or extra signed gap assumption is needed for this computation. At each fixed mask and position on that grid, write X=∑ᵢ rᵢ(mᵢ+1/2) for any real projection of the packed middle digit at any odd frequency. Here r is the vector in jointquad.md. Use all eleven donor cells at the position. The non-donor translations are arbitrary. Put Y=X−E X, with expectation on the donor grid. K is the spectral maximum in spreadH.md.

The table is simultaneous in every such projection and position. Each grade x has an additional exceptional probability of at most 4 exp(−x) for the eleven prospective masks, or 4.04 exp(−x) on the reached selected law. This is beyond the common exclusions above. On that grade,

    E Y²≤v,    E Y⁴≤f.

| x | K at most | v | f in millions |
|---:|---:|---:|---:|
| 3 | 1179 | 2890 | 36 |
| 7 | 1369 | 2890 | 41 |
| 14 | 1680 | 2929 | 51 |
| 24 | 2098 | 3004 | 83 |
| 36 | 2577 | 3112 | 138 |
| 50 | 3118 | 3277 | 251 |
| 64 | 3646 | 3493 | 462 |
| 76 | 4092 | 3736 | 797 |
| 86 | 4460 | 3982 | 1219 |
| 94 | 4752 | 4186 | 1663 |
| 100 | 4970 | 4366 | 2113 |

Run PYTHONPATH=../l3 python3 -B dirprice.py. The optional dirlocal.py evaluates localtilt.md and tiltsquare.md at these triples. The output order is x, then (b,m,n) for each radius .96 and 1.72 respectively, then the upper cost in tiltsquare.md at q=5, δ=.06. For a mask-dependent application one can use the first satisfied grade, with prospective mass at most min(1,4 exp(−x_prev)) after the first grade, and discard grade-100 failure only before amplifying a bounded event. These probabilities do not allow an unrelated random factor to be fixed while averaging masks. For a mask-only score h_x constant within each grade, its contribution at an extra Hölder weight w is at most

    w log(1.01 ∑_x min(1,4 exp(−x_prev)) exp(h_x/w)),

where x_prev=0 in the first grade. Alternatively keep the whole first-grade partition inside the earlier joint bound. If the grade-100 bounds of lowerprofile.md were already purchased, only the last two grade-100 exceptions below are new, taking the same first partial-sum ceiling for K.

## Four tests per grade

Use the mask parameters V,m of lowerprofile.md at x. Its two tests each cost exp(−x). The K column comes from the k=1 partial sum. One may use the smaller of that threshold and the stated K, as both pass the identical Markov test in caps().

For the third test take β and t from the first two integers of grades[x] divided by 100. Require |gᵢⱼ|≤β min(nᵢ,nⱼ). Use the transfer proof in relax.md with signed exponent t(ηg−β nᵢ). Thus the occupancy multiplier on a singleton becomes exp(tβ), with omitted constant exp(−2·341tβ), and the two edge factors are cosh(t) and cosh(2t). As before the full cycle subtracts a nonnegative term, and lag 64 vanishes. The checker bounds the probability at each signed pair by exp(−x−11), so the union costs at most exp(−x).

The fourth test concerns four distinct sites with positive Fourier residues. For each h of type 1111,1112,1122,1222 impose Q(h)≥T_h, uniformly over all ordered sites and signs. For each type, in this order, the tuple (e,r,s) in the checker sets T_h=e and the ternary density and multiplier in finnermask.md to r/100 and s/100. Again the total magnitudes are small enough that no local cap applies. Each computation verifies a probability exp(−x−24) per assignment, so the union over at most 4·8·128⁴ assignments costs below exp(−x). Write T=T_1111. In every grade T≥400.

## Four distinct sites at the chosen frequency

Use p,q of the directional estimates of lowerprofile.md at the given V,m, now using the tighter β in the edge bound and the functions b(n) of that note. Only h=1,2 there are needed. The same convexity proof holds. The two- and three-site small-harmonic estimates of relax.md retain gaps 120 and 74. Use L(h) from lower() there with the present β for the four-site estimate, so Q(h)≥Q(1)+L(h). Put n=682−m, J=4n−T and

    D=max(T,T_h−L(h)),

using T_h=0 on other types. For a fixed ordered list of four distinct sites write N for the sum of their nᵢ and S=2∑_{i<j} εᵢ εⱼ gᵢⱼ. Then Q(1)=N+S. Put y=−S/(N−T), so y≤1 and N−T≥J>0. For j=2 or 4 let

    B=T+floor(4J/5),    u=max(1/5,(4n−D)/J),
    cⱼ=max(5ʲ G^(B−T), G^(D−T)/uʲ).

We have

    G^Q(h) ≤ G^L(h) [G^B + G^T cⱼ yʲ].

For y≤1/5 the first term suffices. Otherwise compare G^(max(D,N−y(N−T))−T)/yʲ on [1/5,1]. Before the cap at D becomes active, its logarithm is convex. Afterwards the ratio decreases. The endpoint at 1/5 is bounded by the first choice for cⱼ and the cap starts no earlier than (4n−D)/J. This proves the claim, including when the cap already applies at 1/5.

Average over the Fourier signs only. As in fourprofile.md, E_ε S⁴≤16·28 ∑_{i<j} gᵢⱼ⁴. Also E_ε S²=4∑_{i<j}gᵢⱼ². To sum over the sites, set

    dᵢ=nᵢ−T/4,   d=n−T/4,   α=341/(4m),
    Bᵣ=64 [1.75·1.75² V + 3.415·.1875(V+341²)].

Then ∑_{i≠j} |rᵢrⱼ|gᵢⱼ²≤Bᵣ. By arithmetic-geometric mean this sum is bounded by the one with rᵢ² in place of |rᵢrⱼ|. By the 64-periodicity and the quarter turn, this is half the sum using wᵢ. Expand g=1.75 A+S in the terminology of lowerprofile.md. The lag identity cancels the cross term, ∑wᵢ=224, and max wᵢ≤3.415. This proves the displayed bound.

Since (N−T)ʲ≥4ʲ∏dᵢ^(j/4), split the factors between the two sites on an edge and the two remaining sites. On the edge use 1/√(dᵢ dⱼ)≤1/d for j=2 and gᵢⱼ²/(dᵢdⱼ)≤(β n/d)² for j=4. On either of the two other sites, Cauchy and the singleton chord give

    (∑ |rᵢ|/dᵢ^(j/4))² ≤ Mⱼ=128·112 [(1−α)/(682−T/4)^(j/2)+α/d^(j/2)].

Thus against the product of the four absolute projection coefficients, summed over all ordered lists of distinct sites, the sign-averaged y²,y⁴ cost at most

    C₂=(24/16) Bᵣ M₂/d,     C₄=(16·168/256)(β n/d)² Bᵣ M₄.

Use the better bound separately at each ordered tuple h of positive magnitudes summing to at most nine. The total small four-site contribution is therefore at most

    s=∑_h G^L(h) [114⁴ G^B + G^T min(c₂ C₂,c₄ C₄)] ∏ᵢ spectrum(1)[hᵢ].

The checker rounds this upward. This is a bound on an individual real projection without angular averaging.

## Centering by the signed third moment

Write K₀=21.25, μ=E X. By relax.md with the preceding four-site replacement, before centering,

    E X²≤v=ceil(2890+30(p−12)),
    E X⁴≤F=ceil(26250000+441000(p−12)+11200 q^(3/2)+s).

Here the second moment uses 112(21.25+1.4)+353<2890. For the mean use the marginal Fourier estimate of martcov.md and the same singleton chord with Cauchy as above,

    |μ|≤a=120·5.224 [(1−α)G^682+αG^n] +114·28 G^1364.

To bound the third moment subtract 3·112 K₀ μ before taking absolute values. In the expansion of X³, this subtraction replaces Uᵢ³ by Uᵢ³−3K₀Uᵢ and Uᵢ² Uⱼ for i≠j by (Uᵢ²−K₀) Uⱼ, with the original coefficients and multiplicities. Use Uᵢ=mᵢ+1/2. Refer to A_g and O of jointquad.md, with subscript g specifying the gap in A. Then

    |E X³−3·112 K₀ μ| ≤ M
     =224·24 + 6[A₁₂₀(2)A₁₂₀(1)p+114²·79·28 G^3780]
        + A₇₄(1)³ q^(3/2)+114³·28³ G^2300.

Indeed the single-site bound O(3)+3K₀ O(1) is below 24, and ∑ |rᵢ|³≤224. Use the two-site estimate for distinct i,j with the constant term removed and |rᵢ|≤2 for the extra power. For residue sum at least ten on two sites, the 102 unmatched taps on each pay at least 3780 since min(108,h₁²)+min(108,h₂²)≥50. On three sites use the triangle estimate with gap 74, and 2300 for the tail by finnermask.md.

Finally E Y²≤v and

    E Y⁴ ≤ F + 4|μ| M − 6(4760−v) μ²
         ≤ F + min(4a M, 4 M²/(6(4760−v))).

This follows by expansion, dropping −3μ⁴, using 2·112 K₀=4760 and maximizing the concave quadratic. In each grade v<4760. All bounds are conditional on the comparison grid at the fixed translations, including the signed centering term.
