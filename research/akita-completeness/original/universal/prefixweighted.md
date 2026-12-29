# Including all 20 opening-row products in the low and image bound

The eight prefix opening-row products can be removed from the [118-product residual](bandclasses.md) without assuming that they are independent of the fixed T₁ readings used for the low estimate. This gives 126 charged products, with 174 left. The argument controls products of X₂ rows 12 and 13. It leaves the separate L2 opening in the residual.

Use the same fixed input, query, passing root proposal, L1 point, 4+4 sources and 25 classes as in bandclasses. Keep every definition there, extending B to

    B = {120,…,139} ∪ {160,…,229} ∪ {i : 230≤i<290 and i mod 10≥4}.

Compute dⱼ, Iⱼ, Rⱼ, Dₕ and D₁ with this B and the original designated σⱼ. The following bounds include the common exclusions, in units of 2⁻¹³⁶.

| h | E_fresh [1_S 1{p₃<1/40} r^(−Dₕ−3D₁)] |
|---|---:|
| 1024, 1024, 1024, 1024 | < .041 |
| 2400, 1600, 1400, 1150 | < .53 |

These bounds also hold for all subsets without the activity restriction, so the tilt can depend only on the remaining components. They give ordinary bad-admission bounds on Dₕ=0. The remaining tail and missing-source cases are open. Neither native rank nor a change to Akita is required by this estimate.

## The two lists

Use the common [heldbands](heldbands.md), [mixedsix](mixedsix.md) and paired threeanchors submeasure of bandclasses. The checker verifies that each class has at most one opening product in each band, prefix included. When a prefix opening occurs there is also at most one early raw product per band and one late raw row across the exterior bands.

Fix a k-subset A of a class. If it uses no prefix opening, take exactly the bandclasses estimate. Otherwise let p count its prefix opening plane occurrences. Keep the notation β and J of that note. Let γ be the part of β from the p occurrences, so each contributes r^(energy−5170). Given two fixed earlier T₁ readings F, use the following two comparisons.

1. Hold all early raw products through heldbands, plus the openings used in this set. The prefix openings retain their original joint law with F, while the nonstructural early raw and exterior opening products admit the independent grid comparison.
2. Hold all late products and all exterior openings through mixedsix, keeping F. Include on this list also any exterior early products whose bands are unused by the late products in A. These products are on both lists. There is at most one requested raw per band on this second list.

Count o plane occurrences from products on both lists and x from raw products on just one list. Count all designated images even when structural. The remaining p planes belong to γ. Each prefix opening product with nonzero fixed multiplier is individually uniform and they are jointly independent on their original marginal, since their setup bands are disjoint. Thus with M of [coupled](coupled.md),

    E γ^d ≤ M(d)^(dp).

This marginal statement need not hold after conditioning on F.

## Earlier masks with the prefix weight

Keep the notation a_ξ, E_ξ, Fᵢ(v), Jᵢ(v), Hᵢ(w), Aᵢ(w) of coupled. For any finite d used below and positive i≤192 we bound the earlier term with the prefix weight on the original joint law,

    ∑_{ξ in bin v} a_ξ E [γ^d |E_ξ|⁴] ≤ ρ²⁰⁴⁸ Gᵢ(v,d).

Put U=Jᵢ(v) M(d)^(dp). Form the following candidates for V(w).

* The pointwise bound on γ gives M(∞)^(dp) Aᵢ(w).
* Choose c in {2,3,4,6} with i c/(c−1)≤192. Round i c/(c−1) down to the even integer l. With b=i c−l(c−1), a=2(c−1)−b take

      M(cd)^(dp) [H_l(w)^a H_{l+2}(w)^b]^(1/(2c)).

  Omit the second moment in the product if b=0.

Take V(w) to be the minimum of the candidates and set

    Gᵢ(v,d) = min(U, ∑w P₄(w) min(2U,V(w))).

To prove this, first enlarge the frequency bin to the annihilator of the corresponding product subgroup. The summands are nonnegative. As in (2) of coupled, expand the fourth power with the four earlier masks and add independent subgroup variables. At fixed mask sums and fixed earlier readings the translated moment is bounded above by Jᵢ(v), by Fourier positivity. Integrating γ^d gives U.

Alternatively separate the two sides, paying one half times the absolute i-th moment on each. At fixed mask sums let X be one side, including the added subgroup shift. It is essential to keep the mask sums fixed at this step. If the sum on this side is in bin w, Hölder gives

    E [γ^d |X|ⁱ] ≤ M(cd)^(dp) [E |X|^(ic/(c−1))]^((c−1)/c).

Only the original marginal of the corresponding earlier reading is used in the last factor. Interpolate between even moments at l and l+2. Each even moment is bounded by ρ²⁰⁴⁸ times the corresponding H by the earlier grid comparison of coupled. This proves the second candidate up to that common density. Using the supremum of γ gives the first. At fixed mask sums minimize against U. Apply min(U,A+B)≤min(U,A)+min(U,B), then sum with the marginal P₄(w) bounds. The two earlier sums may coincide or be independent. This proves the claim and keeps their valuation probabilities intact.

## Putting the comparisons together

Use the coupled argument through the nonnegative Fourier sum after dropping L1 passage. In a bin take m=6,8,10,12 and q=m/(m−4), or drop the late characteristic and take q=1. Put d=2q. The late factor in the Hölder comparison of coupled is unchanged. For the image factor apply Cauchy to

    ∑_{ξ in bin v} a_ξ ∫ β^q |E_ξ|⁴

using the two lists above, both with weight a_ξ |E_ξ|⁴. On each list take the common o planes to power q and the planes occurring only on that list to power 2q. Thus the first list keeps γ^d and the second keeps no prefix opening. Integrate the respective independent grids. For the first list use the new earlier term and for the second use (2) of coupled. This bounds the displayed quantity by

    ρ²⁰⁴⁸ M(q)^(qo) M(2q)^(qx) [Gᵢ(v,d) Fᵢ(v)]^(1/2).

After combining with the late factor a valid contribution to the signed i-th moment, up to the common 1.001, is

    Pₘ(v)^(4/m) M(q)^o M(2q)^x
        Fᵢ(v)^(1−1/d) Gᵢ(v,d)^(1/d).

Use one for the first factor when dropping the late characteristic. At m=4 use P₄(v) M(∞)^(o+x+p) Fᵢ(v). Take the minimum in each bin, sum and apply the common density. For the zeroth moment the two-list Cauchy bound with no F gives M(1)^o M(2)^(x+p).

For p>0 the Taylor degrees and transition energies of coupled are replaced by (84,7072), (98,11168), (68,11008), (58,12544). These reduce the use of high-order moments after the extra Hölder step. Denote the resulting bound on the joint integral by Z. For p=0 keep the previous Z.

## Completing the score calculation

The image caps of bandclasses still apply at the same cost. On any new three-plane tile there is a prefix opening, an exterior early raw and an exterior late raw on different bands. Pair the early raw first with the opening via heldbands and then with the late raw via mixedsix. The common plane here is the early raw. This gives the same Cauchy bound. With at most two non-designated-zero planes the individual comparisons suffice as before. No new tile with three planes is of type 10.

The sample lower bounds are unchanged. For the upper bound the checker records the selected late bands and the band of each eligible exterior early product. On sets with p>0, any recorded early occurrence on a band with no selected late product moves from the count x to o. This depends just on positions. The resulting coefficients after the class lower bounds have approximate log₂ values −151.777, −149.339, −146.574, −145.971 and −141.209. The two totals including the common losses are below .04093 and .52167 in the stated units.

The local sufficient condition at the end of bandclasses now uses **20 Z** on its right, and would give ordinary bad-admission mass below .59 · 2⁻¹³⁶. Its proof carries over because only Z, the charged images and the residual have changed. That condition remains unproved.

Run python3 -BP prefixweighted.py after the bandclasses checks. Integer upper roots use upward rounding before any bit truncation and an exact power check. Decimal output is diagnostic. These are arithmetic checks of the written probability estimates.
