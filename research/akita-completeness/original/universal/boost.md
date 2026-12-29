# Early fixed products can strengthen the split trace bound

Use the repeated nonzero block of [extprice.md](extprice.md). On the event of a returned root mask let Fᵢ be X₁ row i for i<65. It is fixed before setup. For each residue class modulo eight suppose at least m of these rows are nonzero. No rank, lift or joint independence of the F products is needed. For instance any whole nonzero native slot whose six planes lie within a row i<60 certifies a nonzero Fᵢ unless the sum of the 1024 expanded masks is zero. This follows by multiplication by a unit on each big sign and recomposition on root passage. For any single such slot the equality exception on a returned proposal is <1.01·2⁻¹⁵⁸ by orbits.md. The same exception works for every row since the sum is common. Fully occupied repeated blocks give at least m=6 this way.

At T=96·10⁻⁹ the **same** log trace moment in extprice.md has the following ceilings. The cells in the unrestricted column use the raw energy allowance of marginal.md and **no** test on E₂. All operator ceilings refer to ‖A₂ᵀA₂‖ in millions. No estimate on that condition is implicit.

    m     E₂≤180M,800     unrestricted,2000     unrestricted,3500
    2          10.09             12.10                 13.19
    4           9.89             11.84                 13.00
    6           9.26             11.19                 12.34

For m=6 the unrestricted version at 4000 costs 12.90, and at 4400 costs 13.51. For the unrestricted ceiling, in addition to the earlier exceptions take the joint <2⁻¹⁴⁰ cost from marginal.md. Its allowance is 76,735,993 on the 110 raw products. Use at most 14336 on the other 15808 cells preceding them and the 264 nonbinary suffix cells. The 384 binary cells cost at most 224 each by [suffixcap.md](suffixcap.md). The result is below 310 million. The added setup cost of the argument here is <2⁻⁶⁷⁵. Run exboost.py, boost.py, cohort.py and extprice.py with ../l3 on PYTHONPATH. The trial code includes an optional m=8 W estimate, which requires eight nonzero rows in each class.

## A joint marginal with any one active F

Use the notation of [phase10.md](phase10.md) at P=1. In a single cohort let Y be its five or six distinct interior products in progression of step eight in T₁ index. For each chosen early Fᵢ in that class, fix t and its T₁ product. On the kernel the V image has dimension at least nine on each big sign, with annihilator independent of t. We claim Y is jointly free on these directions except on the stated small marginal mass.

On one sign of size H=q^1024, let the eleven digit slots of t initially be formal variables. For a nonzero linear combination of the Y, the map from these eleven variables to its multiplier on V is cyclic with rank the number of nonzero Fourier frequencies over a splitting field. Up to permutation by the step of the progression and a monomial, the Fourier multiplier is a polynomial of degree at most five. Either its rank is at least ten or it vanishes on one nonconstant orbit of five roots, in which case it has rank six. The latter case gives at most two projective coefficient choices by the two irreducible factors. Projecting through the V annihilator loses at most two dimensions. On a formal uniform assignment over the sign field the probability of any dependence is thus bounded by

    2/H⁴ + ((H⁶−1)/(H−1))/H⁸ < 1.

Hence a nonzero minor of degree at most six exists. Apply the successive leading-coefficient argument of phase150.md on the true t distribution. Each digit slot has a nontop 256-word portion in the first half, and with all other digits prescribed this portion is injective on either sign. Counting the other digits before normalizing gives the per-root bound (5·8⁹/q)²⁵⁶. Union over at most 65 early products, both signs and degree six. This yields the claimed setup cost. First integrate Y on successful leaves and then forget t. The chosen F product alone is uniform by a nonzero short slot. Thus Y and this one F product admit a joint uniform upper comparison, before earlier stopping indicators. Nothing requires the different F products to be independent.

## Unequal replica counts

Use [cohort.md](cohort.md). At a fixed Fourier monomial, take the product of absolute mask characteristics in the m earlier rows. Bound by the average of their m-th powers. For each term use the preceding joint comparison for that one earlier row together with Y. The grid density with up to seven products times the L2 selection factor remains below 1.011. If φ is the conditional characteristic on one grid and the number of interior rows is k, the resulting factor is at most

    E |φ|^m · (E |φ|²)^(k/2).

Thus in each A_d used there, add one independent grid acted on by a sum of m masks. In the odd case split the new factor identically into both branches. At m=2 the previous checked profile with d+1 pairs suffices. The low-plane valuation probabilities may always ignore this additional grid since it enlarges the output subgroup.

At m=4,6,8 write b for the added mask sum. For the middle conditional second-moment bound use harmony.md with list (2,…,2,m) on h=1,2. Every unaliased raw argument then has magnitude at most 64, and the checker includes both true and aliased arguments through this limit. For other frequencies just keep the original bound, dropping the extra absolute characteristic factor. For the first moment let x be the original sum of squared entries of the d pairs. Add the further scalar cost

    Z=x+Σᵢ min(48,bᵢ²).

In the singleton chord for h=1,…,7 one may now take z=max(min(12,h²)x,Z). Indeed the first bound ignores the new mask and the second charges every mask at harmonic one. Even when h>2 one can use this improvement only if all raw costs justify it. For h≤7 and m≤8 a single coordinate has transformed unaliased arguments ≤112. Aliases can bring these within 16 of a multiple of 256, at which the same 192 cap holds by the digit-characteristic bound. The paired pre-transform argument therefore remains valid. For the high category continue to discard the extra factor.

For positive a in the trial list, in hundredths, bound E exp(−aZ) by multiplying the two-mask convolution factors of cohort.md for the d pairs, and a separate factor

    (Σᵢ gᵢ exp(−a min(48,i²)))^128 / (2^129 z^31)^m,
    gᵢ=[Xⁱ](1+zX+z/X)^m.

This is the support fugacity bound of mask.md, minimizing over positive z in hundredths. Markov gives a lower quantile of Z by taking any integer u for which exp(au) times this bound is ≤2⁻ʲ. The initial numerical proposal for u in boost.py is checked by rational inequalities, with the trivial u=0 always available. Align all quantiles as in cohort.md. For clarity, when improving the cost by the maximum of two lower bounds on z, the two corresponding costs are combined by **minimum**. Its powers have superlevel sets equal to intersections of the respective superlevel sets, so the same layer-cake proof applies.

The four log prices for each slope then enter the same weighted sum as in cohort.md, with .011 for the common density. In exboost.py the unrestricted checks use 310 for the energy ceiling. These estimates do not establish entrance to the stated shape ranges or the additional hypotheses of onerow.md.
