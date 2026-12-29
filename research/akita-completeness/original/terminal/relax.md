# A variable contribution from the eleven signed masks

The test P₃≤20 in jointquad.md cannot simply be discarded at prospective cost exp(−100). On the full subset of supports in positions 0…125 the first signed autocorrelation A₁ can reach 83 with probability **greater than exp(−47.4)** on the original prospective law. This violates the test by thirdmask.md. Indeed there are binom(30,j−1) binom(96,j) supports in that interval with j runs, all in the colex prefix. Their first autocorrelation is the sum of 31−j independent signs. The checker convolves the exact counts over eleven masks. This observation concerns only an auxiliary condition on fresh proposals.

Here is an alternative with no additional hard mask tests from jointquad.md. Use the earlier law and pre-L2 tests of biasprice.md, and the same residual A,F for all six rows in jointquad.md. Keep the ordinary earlier overlap and occupancy exclusions, the transfer and phase premises, and the earlier bounded removals through biasprice.md. Pay the following further bounded-event exclusions, all before exponential amplification.

* Use finnermask.md at 1.01 exp(−108).
* The modified edge and four-site comparisons below cost 1.01(exp(−108)+exp(−105)). Omit the edge exclusion of thirdmask.md.
* Use the binary exclusion and diagonal removal of diagprice.md with the modified quantity D′ below, at total cost exp(−102).

With v=.0058, t=v/.248, set W as below on the **actual** eleven L2 donor masks. The priced part of v(J−192) costs at most .214 at total Hölder weight .35. More precisely it suffices to retain

    v(J−J_ZZ+2t(A+F)+W)

with all the other radial.md terms at the remaining weight .65. This is a joint estimate, so it does not require those other factors to be independent of W. For example, a log moment of the remaining exponent divided by .65 of at most (10.70−.214)/.65 meets the moment target of tierprice.md. Neither that estimate nor the pre-L2 tests have been established here. Run python3 -B relax.py after the prior checks.

## Statistics of the actual masks

Use the Cᵖ and the two patterns of w in jointquad.md. Write P₁,P₂,P₃ for the realized maxima over the two patterns of the left sides in that note. Set

    p=max(12,P₁),    q=max(15,P₂),    z=∑ᵢⱼ δᵢδⱼ(C¹ᵢⱼ)².

Here δ=(1,2,2,2) repeated. One may always replace z by the upper bound 2 G^928 (p+q). Indeed cosh² x=(1+cosh(2x))/2 and ∑ δᵢδⱼ Cᵃᵢⱼ≤4Pₐ by averaging the two patterns. For each w let D,E be symmetric 128 by 128 matrices with zero diagonal and off-diagonals

    Dᵢⱼ=(wᵢwⱼ)^(1/4) G^((nᵢ+nⱼ)/2) cosh(3gᵢⱼ log G),
    Eᵢⱼ=(wᵢwⱼ)^(1/4) G^((nᵢ+nⱼ)/2) sinh(3gᵢⱼ log G).

Take r=min(P₃², max_w tr(D⁴+E⁴)/2). The following rows give upper bounds using any indicated upper limits on the actual four statistics. The final column includes the .214 part and vW. The remaining statistic J−J_ZZ+2t(A+F) stays in the other terms.

| p | q | r | z | W at most | Log cost at most |
|---:|---:|---:|---:|---:|---:|
| 12 | 15 | 400 | .1 | 72 | .632 |
| 24 | 60 | 5000 | .3 | 126 | .945 |
| 30 | 100 | 20000 | .7 | 201 | 1.380 |
| 40 | 250 | 50000 | 1 | 362 | 2.314 |
| 60 | 400 | 100000 | 2 | 644 | 3.950 |
| 100 | 800 | 200000 | 5 | 1351 | 8.050 |

The function W is defined for larger values too. Alternatively give W an additional Hölder weight b<.65 at log cost b log(1.01 E_fresh exp(vW/b)) using the original single prospective proposal. This would leave .65−b. The 1.01 is first-selection domination and the fresh expectation is over just the eleven masks. There is no claim that this further expectation has yet been bounded.

## The two replacement exclusions

Use the transfer calculation of thirdmask.md with the signed exponent ηg−.42 nᵢ and no A term. Thus u_j=exp(.42(2−d_j)), c_j=cosh(d_j), with omitted constant exp(−.84·31). The full cycle correction still subtracts a nonnegative term. At every lag except the identically zero 64, the upper coefficient M gives

    exp(−.84·341) (M/2^98)^11 < exp(−119).

Outside a union of prospective mass below exp(−108), |gᵢⱼ|≤.42 min(nᵢ,nⱼ). Separately for all four distinct sites and every sign choice let Q(1) be the combined cost of the signed unit frequencies in jointquad.md. This equals the sum of the weighted squares of the corresponding pre-packing taps, with weights d_j. In the calculation of finnermask.md take the four magnitudes equal to one, density .33, x=1.06 and threshold 400. No cap applies since each tap has magnitude at most four. The probability per list is below exp(−127). Thus Q(1)≥400 simultaneously outside prospective mass exp(−105).

## Low harmonics and cycles

For two or three positive residues with sum ≤9, the gap proof of jointquad.md now gives respectively at least 464(1−.42) and 464(1−2·.42), so use 120 and 74. At four sites let h be the positive integer magnitudes, with sum ≤9. Let u be the product of the two smallest. Then

    Q(h)−Q(1) ≥ 400(u−1) + ∑ nᵢ(hᵢ²−u) − .84∑_{i<j} min(nᵢ,nⱼ)(hᵢhⱼ−u).

This uses Q(h)−uQ(1), with every difference on a pair nonnegative. For the last two terms integrate the level sets as in thirdmask.md. The interval [0,464] uses the full set and the remaining length 218 uses the minimum over all subsets, including the empty set. Rounding this lower bound down to an integer gives L(h) in lower(). The sum of G^L(h) times the four Fourier amplitudes from spectrum(1) is below 2000.

For the Q(1) factor alone the matching proof of jointquad.md gives P₃². To obtain the alternative r bound, take the product on all six edges with edge factors

    G^((nᵢ+nⱼ)/3 + 2 εᵢ εⱼ gᵢⱼ).

Use the three Hamiltonian cycles of the four sites, applying Hölder with exponent three to their products of square roots of the edge factors. Each edge appears twice. Use the product measure with mass |aᵢ|/2 for each site and sign, a the real projection direction in jointquad.md. On one cubed cycle, the sign average gives the product of the coshes plus the product of the sinhes, since only the empty and full cycle have even degrees. This combined average is nonnegative. It is unchanged under simultaneous translation of all sites by 64 since the individual sign flips on g can be absorbed in the sign average. Under this translation the products of the four absolute direction coefficients have average at most ∏ √wᵢ /2, with the factor 1/2 applied once. This follows by Hölder on the two orientations and aᵢ²+aᵢ₊₆₄²=wᵢ. Extend the sum over distinct indices to all closed walks with adjacent vertices distinct by nonnegativity. This gives tr(D⁴+E⁴)/2, and proves the alternative in r.

## Conditional moments

Use the expressions from jointquad.md with the following bounds. Write m=353+30(p−12). The mixed fourth, middle fourth and bounds on the middle evaluation second moment are

    Uₘ=4 [9200000+185000(p−12)],
    U₄=min(855⁴, (8/3)[26250000+441000(p−12)+11200 q^(3/2)+2000 r]),
    V₋=max(0,224·19.85−2m),      V₊=224·22.65+2m.

Indeed each increase in P₁ affects only the pair sums, with the same 120 gap. Their slopes in the second, mixed real fourth and pure real fourth estimates are below 30,185000,441000 by moments(). The triangular term with gap 74 has coefficient below 11200 and the whole four-site low harmonic term is bounded by 2000 r. It is safe to add these terms to the prior real fourth bound, keeping the entire old allowance, since the two large-frequency tails together were reduced in finnermask.md. For the deterministic cap note that the absolute complex evaluation is the largest real projection and 7.5·114=855. The other pair and single-location estimates are unchanged.

## The three parts of W

The definitions below use nonnegative real square roots. The routine proxy() uses upward-rounded roots for the upper evaluation. All three parts are nondecreasing in the supplied statistics.

**Conditional diagonal trace W₁.** Use the entire calculation of B_diag in jointquad.md with Uₘ, U₄, V₋ and V₊ in place of 36800000, 70000000, 3740.4 and 5779.6. To specify the constant, let

    L₄=8(22·112)²,  T=L₄+U₄+2Uₘ,  D=T−(21·224+V₋)²,
    V=22·224+V₊+2.4·224,   L(x)=64x+4·136√(xV)+4·3584 V,
    b=2·10⁻¹²[(49/16)(1022 L(D)+2 L(T))+(3/16)1024 L(T)].

Use q₀,d₀,Z of the high term of jointquad.md, recalculating the rounding fourth root as (L₄^(1/4)+16 U₄^(1/4))/256. Define

    W₁=(√b+√q₀+√(d₀ Z))²/(1−d₀/(8·10⁻⁶)).

Here d₀<8·10⁻⁶ even using 855⁴. The conditional variance trace is bounded by W₁+8·10⁻⁶ ∑Yᵣ. Subtract W₁ inside the first comparison at weight .248, then the constant 146 of jointquad.md becomes 76. The term W₁ may be subtracted pointwise since it is fixed before the donor cells are varied.

**Off-diagonal trace W₂.** Set w=max(0,V₊/224−25.81), θ=w/256 and

    W₂=(896·64·13/(8·10¹²)) ·2·15900000
       · [w+2w/16+θ+2√6.86 θ/.68].

Indeed the coefficient for the middle variance in neartrace.md increases by w. The cross trace coefficient g(K) increases by w/16 on each of the two roles. The rounding variance in the high term increases by at most θ above .34², by expanding the (L+16U)/256 covariance and using the same .32 bound. Thus the high coefficient increases by at most θ+2√6.86 θ/.68, using the tangent of the square root at .34². The averaged trace formula and E_Z+M≤15900000 of bprice.md give the displayed W₂. Subtract it from B pointwise before using the weight .022 argument with unchanged cost 92v.

**Initial diagonal W₃.** In diagprice.md the logical off-diagonal second moment contribution, after the packing and frequency weights, now has joint norm bound

    √c (A(1)² √z + 224 T(1,1)) ≤ 2.76 √z+.001.

The same bound holds pointwise. For this one calculation scale the logical off-diagonal correction down to the earlier allowance, multiplying it by min(1,.938/(2.76 √z+.001)). This restores its squared bound .88 in the full Parseval calculation and preserves disjointness of logical supports. The resulting norm difference is at most (2.76 √z+.001−.938)₊.

In the centered high covariance estimate the bound q(K) of diagprice.md increases by at most θ for the same reason as in W₂. Multiply just the conditional high covariance part by q(K)/(q(K)+θ) at the realized K. This restores the old pointwise cap on each evaluation variance and cannot increase the sum of variances. The removed part is positive semidefinite and has evaluation variances ≤224θ, with the same sum bound 64·77 per cell. Thus its norm is at most √(6.5·10⁻¹²·6·171²·224·64·77 θ). These scalings affect only the mathematical upper bound on D₀. They are independent of the eleven donor digits at fixed masks and translations.

Let D′ be the squared norm of the resulting six blocks. The event-average proof of diagprice.md applies to D′ with no change, including its discard D′>b(104) and integrated positive-part comparison. By triangle and weighted Cauchy,

    D₀ ≤ 1.2 D′ + W₃,
    W₃ = 6[(2.76 √z+.001−.938)₊ + √(6.5·10⁻¹²·6·171²·224·64·77 θ)]².

The exponential integral in that proof at s=1.2v/.08 gives log cost ≤60v after the .08 weight. The saturated tail slope still satisfies 10s<1.

Finally W=W₁+W₂+W₃. The preceding comparisons together cost at most

    .248 log(1.01²)+v(76+92+60−192) < .214

and leave the stated terms. This proof is for the original law on the retained event. In particular one cannot drop the residual W on a rare mask and charge its probability as though it were independent of the rest of the moment.
