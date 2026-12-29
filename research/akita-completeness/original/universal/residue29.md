# A Fourier estimate for the four remaining images of row 29

Use widephase.md with full native rank, d=0 and e≤415. Thus T is independent of the setup prefix P of 640 big slots. Only for band 1 also assume T independent of the **joint** observation (P,D), where D is the formal root opening product. No achievable upper-product lift, shortening hypothesis or assumption on the early T₁ products F is imposed. Then each of the four images of X₂ row 29 at bands b=0,1,2,3 admits a separate uniform marginal comparison with additional total error below **2⁻²⁴⁷**. This leaves at most 32 separate groups for all 300 products. In particular the result admits no inference about conditional uniformity of the four images, even given just the other products of the same band. These are additive errors on bounded tests. Each individual marginal can equivalently be trimmed at this cost to a submeasure with density ≤1.000000002 against the uniform field comparison, as explained below.

Use the original StockFold.lean and StockSource.lean and a fixed returned root proposal. Work under a single fresh L1 proposal, fixing its mask and point before the setup calculations. The passage comparison costs 1.000000002, and later indicators may be dropped. The values in the argument can be calculated for nonpassing proposals too. Use the common B₀ substitution and exterior correction of widephase.md, charging its failure only once outside this estimate. We use real affine directions on the actual setup at every rank test. The substitutions below are just for pricing rank failures. Run residue29.py with the cited earlier checkers.

## What varies

Write Y_i=T₁[i], H=Y_108, Z for its last 1024 words, and U for the setup. Fix the true root readings T,A,D and B₀ as in widephase.md, the first sixteen big slots and G. This fixes X₁. Next fix all Y except H. Take the remaining observations below. They are now affine on the current leaf.

1. Fix all setup slots [64b,64b+53) and [208,216). Here b is the chosen low band.
2. Fix the 2047-coordinate upper A₁ quotient and the 511-coordinate formal D₁.
3. For each of the four formal B₁ products retain its 511 coordinates with the **H contribution omitted**. Only the last product changes by this omission. Its slice starts at index 82, so its H contribution is a function B_V(H) of H and the 64 setup chunks of width 256 on V=U[208:216].

The first 64 ordinary cells of X₂[29] are the expansion of Z. They give the target hash L_R(Z) with key R=U[64b:64b+4]. Every remaining nonpadding cell is fixed except for dependence through B_V(H). Indeed the next 128 cells come from Y_109, and the first 16 setup slots determine the L1 compression stages given the reductions. Consistency depends only on X₁, the point and masks. Padding starts at cell 30536−29696=840, within the 53 reserved positions. Thus on each such leaf the entire target image is

    L_R(Z) + f(B_V(H))

for some fixed function f with arbitrary dependence on the leaf. The keys R,V are disjoint even at b=3. They need not be uniform on this leaf. We first bound the effect of linear restrictions on H via width-2048 Hankel matrices.

## Two rank computations

The earlier price uses the joint uniformity of Y_65 through Y_107 and Y_109 at fixed root observations as above and F=Y[0:65]. For this assertion impose no further observation. Add 109 first, then 65, then 66 through 107. For a test of row i vary prefix slots j in raw(i) of residue29.py. They are at j≥16, j<255 and exclude [129,141). They use only native digits in that row. Restore T outside P and charge 2813 scalar restrictions for A,D,G, then restore B₀. Before adding a row, the preceding Y equations including F give at most p=65 through 108 big module restrictions. On s active big signs a failed dual imposes at least

    (|raw(i)|−p)·1024s−2813

scalar equations in the native digits of row i. Use two bits per pivot, and at most (3−s)q^(1024s) duals. All surpluses exceed 5000 bits.

For clarity on this pricing marginal, use the B₀ substitution first. For band 1 we can then vary native digits independently of P,D and the substituted B₀. The chosen earlier row 109 avoids A₀ in the setup positions being tested. For the other bands in this preliminary rank computation also omit [151,153) and [184,195) from every test **after 109** to avoid D₀ and the compressed part. This leaves the same 5000-bit margin as verified by the checker. The multiplier for G uses the substituted B₀ alone. In row i vary the 256-word native groups meeting its tested positions. They do not change any other X₁ row on the chosen positions. For an interior row this follows from 16≤j<255 and the groups having width eleven chunks of 256 words. For the partial rows the native ends of the whole stream are aligned. Thus after fixing the other digits, the equation matrices are fixed for this count. Use the full grid of native products at density <2, with nonpivot digit assignments counted as in high68.md. The rank projection here does not condition on P or on the extra observations in items 1 through 3.

For the main test consider any functional λ on the D₀'=2048 coordinates of H annihilating its variation after items 1 through 3. Write N=2048 in what follows. Before retaining the A₁ upper quotient some dual ν of those 2047 coordinates must cancel λ on the remaining directions. In the notation of suffix.md take m to be the expanded row-108 mask. It is a unit on the two big signs. On each setup slot j with raw digit multiplier x from X₁[108] the varying part of this pullback is

    θ·red(U_j z) − ν·upper(U_j z),      z=red(mx),
    θ·red(mY)=λ·Y+ν·upper(mY)   for all Y of length N.

This is exactly the two terms of Stock.aQuotient after including the functional of H. Its Hankel sequence of length 2N−1 has first N entries θ and remaining entries −θ_i−ν_i. It determines λ,ν uniquely at the fixed mask, independently of all setup data and other readings. We will only need that the rank of each such Hankel matrix is at most 220.

Use directions on the set late(b,b==1) of the script. It excludes the first 16 slots, the 53 target slots, [208,216), the opening positions [216,220) of rows 108 and 109, the affected A₀ columns [129,141) and column 255. Except for band 1 also omit [151,153) and [184,195). Restore T outside P. Impose the 109 Y equations, the 2813 scalar restrictions from the root, 511 for D₁ and 4·511 for the H-omitted products. Restore B₀ by exterior correction. This uses p≤109 big module equations and g=5368 scalar equations.

For the price of failure only, replace the earlier Y tuple by fresh uniforms as just proved. F is a function of P. Use the common B₀ substitution, dropping the earlier good indicators after the respective bounds. For b=1 use T independent of (P,D), otherwise just of P. Vary the native digit groups meeting the chosen positions of row 108. The other Y equation multipliers are fixed, including row 109 by the exclusions. The same holds for the other contributions to the A₁ dual. The D₁ multiplier does not see rows 108,109 in these directions. The omitted B₁ products have multipliers determined by the earlier Y values and F, and the G multiplier uses the substituted B₀. This justifies a rank count in the raw digits without any multiplier depending on an unobserved value of H. It also explains why the actual dependent A₀ value and any possible dependence between Z₀ and the native table do not cost an extra list.

For n allowed slots and a fixed Hankel sequence of rank r, multiplication by m is invertible, so the raw equation rank is at least (n−109)r−5368 by the two-sign estimate of suffix.md. Choose the same r spanning columns before restriction on every slot as in complete.md. At most tr columns can be top digits, where t is the maximum top count at one fixed within-slot offset over all allowed slots. For r≥221 the resulting saving

    floor((8((n−109)r−5368)−2tr)/3)−64r

is at least 418 bits. The 64r pays for q^(2r). At every rank use at most 2q^(2r) Hankel sequences by rank/tile.md, including full rank. Sum over ranks and bands at grid density below two. By discarding these tests on the earlier marginal we ensure **all** the possible λ for the actual affine restrictions lie in a fixed set Λ of at most 2q^440 vectors. Indeed the degree-220 homogeneous kernel test of rank/tile.md bounds all sequences of rank ≤220 at once by 2q^440, since a lower-degree kernel can be multiplied up to degree 220. One can also use 3q^440 by summing over ranks. The set depends only on the fixed L1 mask. This is a bound on the union of possible Fourier supports, not on the number of affine leaves.

## Centered comparison with the last formal product

Use a prime-field character ψ and normalized expectations. For uniform H on all q²⁰⁴⁸ tuples and fixed keys define the complex measure on the pair (L_R(Z),B_V(H)) weighted by ψ(λ·H). Subtract the product of uniform first marginal with its second marginal, and denote half the sum of absolute values of the resulting signed measure by J_λ(R,V). The Fourier coefficients at frequencies (a,c) are zero for a=0, and for a≠0 equal

    E_H ψ(λ·H + a·L_R(Z) + c·B_V(H)).

By Cauchy and finite Parseval, 4J_λ² is bounded by the sum of squared moduli of those coefficients. We evaluate this last bound at the **unconditional** law of the two disjoint setup keys.

Expand one square using independent H,H′. For a≠0 the average over R vanishes unless Z=Z′. Indeed a difference in the digit lists gives a nonzero packed short difference, a unit of the small ring by grouped.md, and R is a full independent key. The equality has probability q⁻¹⁰²⁴. The first halves of H,H′ are still independent uniform at this equality. If c has width-256 Hankel rank l, averaging V requires that **all 32 chunks** of differences of their first-half digits be killed by this Hankel matrix. The chunks here are unprocessed radix-16 digits as in Stock.outerProduct. Every one of the 32 key chunks is independent of R. Fix the primed half. Extend the first half of H to the digit grid at density η¹⁰²⁴<2, so these equations have probability at most 2·16^(−32l). At c=0 use one. This estimate is valid in absolute value for every λ. There are at most 2q^(2l) choices at each positive rank by the same Hankel count. Consequently

    4 E J_λ² ≤ q^(128−1024) (1+Σ_{l=1}^{256} 4 q^(2l)16^(−32l))
             ≤ 2q^(−896).

In particular E J_λ ≤ q^−448.

On the actual good affine leaf H is uniform on an affine subspace. Its density against uniform is the sum of characters from the annihilator with coefficients of modulus one. The centered variation distance of its joint (L,B) law from uniform times its actual B law is therefore bounded by Σ_{λ∈Λ} J_λ(R,V). Applying any translation by f(B) and forgetting B can only decrease this distance. Even though the annihilator and f depend on observations, the nonnegative upper bound uses only Λ and the keys. Drop the good indicators now and return to the unconditional setup marginal. The expected distance per band is ≤3q^−8. This calculation never assumes that either key is independent of the earlier transcript. In particular the first half of H is not incorrectly held fixed as additional data.

The 5000-bit preliminary and 418-bit main tests and this last distance fit the stated total over all four bands after L1 domination. For the trimming formulation, on each band the positive excess of its marginal over the comparison measure has mass at most its additive error. Remove this excess on each fiber of equal output by proportional reduction. Take the minimum of the four resulting densities on original paths. The total removed mass is at most the sum of their individual costs. This is a mathematical submeasure, with no change to the process.
