# A single earlier average for the original L4 bound

Use the ideal experiment, conventions and order in prebits4.md and finish3.md. Require their F₂,B₂,V₂,B₃,V₃,C₃≤0 and 1/40 admission hypotheses, including the one-donor comparison in finish3.md with exceptional cost ε. For the high-U term use the at most 1.01 first-passing density at L2 from ../l3/earlier.md. There are no U₃ or support restrictions. This is a written implication conditional on **one scalar expectation**. It does not yet establish the expectation. Run python3 -B tilted4.py beside the original terminal scripts.

At the actual pre-T₂ leaf after the L2 response and opening, form A from the two realized segments Z₂ and O₂ and both mean segments as in prebits4.md. Let S,σ be a single independent prospective L3 mask (prefix supports and fair signs). Fix one line before drawing the inputs. Require

    E[1_D exp(T(‖A_S σ‖²−603000000))] ≤ exp(L).

Here D can be the event of reaching this earlier leaf outside any already excluded histories, intersected with the support event below. The expectation includes its earlier subprobability, all prior selection and the L2 opening. No statement conditional on A, no higher moment over S, and no actual selected-mask law is imposed. In particular one can upper bound by a grid comparison carried out on this expression alone with its own density cost. The joint probability of reaching X₄ under the above rank and admission tests with E₄≥25033103 is at most ε+exp(−R).

    T·10⁹    L     R   s·10⁶     U cutoff
      97    17    94     90     1320000
     108    23    94     99     1320000
      97    19    92     90     1310000
     108    25    92     99     1310000

## Support and positions

Use strong and medium as in all4.md, i.e. binary distances (14,8) and (10,4). Every four among the six prospective rows 6…11 must contain one strong and another medium. Exclude failure at cost ≤40(15pₛ⁴+20pₘ³), where pₛ,pₘ are the single-mask upper probabilities of failing these tests. Indeed otherwise four fail strong or three fail medium. At a point with at least one Boolean coordinate additionally exclude any nonstrong row among these six, costing ≤40·18·6pₛ/Q, Q=(2³²−99)⁴. These are prospective, independent of the fresh point, with the 40 price from all4.md.

Use the J bound of all4.md unchanged in its own Hölder integral. Among rows 7…10 there is a strong and another medium, so the ordinary off-diagonal parameter is n=12+8+2+2=24. For lag 64 take the crude (31/2)². Thus K_J=1300 suffices. Keep the original raw D=Dₜ=19220 everywhere.

At a point with no Boolean coordinates, use four equal opening branches, retaining both the low and raw response integrands in each. In rows 7…10 reserve a strong and another medium. Pair the other two, one with row 6 using the face [256,320), one with row 11 using [0,64). These are two branches. Give each reserved row a singleton branch with face [0,64). Every paired branch leaves the strong and medium plus a third full donor throughout its face. Every singleton branch leaves four of the six donors, hence at least one strong and another medium. Outside its face every branch can use all four complete donors. As in three.md the order is to charge low factors in the face using only unprotected donors, followed by the indicated opening rows on the protected positions, then low factors outside. This works with translations independent of the protected positions in this last integral.

At a point with one Boolean coordinate, use six equal singleton branches with the design of three.md (start 256 for row 6, zero for others, flip or restrict at the Boolean axis as there). In particular row 6 uses [240,256) in the special case. Whenever row 11 has no such available face charge that opening at 344960. Each face retains at least three strong full donors. Opening error scores in ranks() cover both alternative faces of each permutable row in the ordinary case, so they do not depend on the permutation or the mask. Exclude ≥2 Boolean axes as in finish3.md.

## Joint raw and low integral

Follow e4.md with two Hölder weights a=.9 and 1−a=.1, keeping the pass indicator in **both** factors. Keep U₃ outside. Rounding is the second factor, as above. The first has the other openings, the low factors and exp(pW/a) where p=s(1+1/270)/1024, u=s/a. Perform the equal branch split just described within it. Write W=‖y‖², y=A'σ+M₀ξ with binary entries still fixed. In each branch linearize by G standard normal, so the exponent is √(2p/a)Gᵀy. Retain only G satisfying

    |θᵢ|≤.065 for all i,      θ=√(2p/a) M₀ᵀG.

On every passing y this loses at most .001 of the positive Gaussian integral. Indeed after the square completion G has mean √(2p/a)y and covariance I. Before row weighting each column of M₀ has absolute sum ≤62 and maximum entry ≤2, by the two-term packing. Thus |E θᵢ|≤(2p/a)124·528 and Var θᵢ≤(2p/a)248. Use the two-sided Gaussian tail and union over 307200 variables. Pay 1000/999 and now drop this copy of passage. The other copy is still used in J.

At fixed retained G, the exponential tilt of ξ factors. Take out its full normalization and integrate the low and opening terms against the resulting independent tilted digits. Their bounds below are uniform in G, signs and translations. Extend the Gaussian integral of the normalization back to the whole space. The subgaussian and determinant bound of e4.md now applies with b=a, including the deterministic A'σ and the whole tilted normalization. The outer power is a. No independence of W from the low factors has been used.

A centered digit is the sum of fair signs times d=1/2,1,2,4. Under linear tilt θ each sign has mean tanh(dθ). The squared modulus of the characteristic function at angle x is

    ∏_d (1−(1−tanh²(dθ))sin²(dx)).

This increases with |θ|. In the opening calculation each squared characteristic is therefore bounded by that for the fixed tilt .065, itself a nonnegative difference characteristic eligible for opening.md. This domination holds for every prime-field frequency and any G. Its collision probability for the four independent lane digits is [∏_d (1+tanh²(.065d))/2]⁴≤2⁻¹⁵, where the product has a divisor two per digit bit. Apply the recurrence in three.md at 15 instead of 16. The common score threshold 2⁻¹⁶ costs <2⁻¹⁵⁵, separately from the Boolean tail. At every retained point use the same pair Cauchy estimate, since the checked moment ratios with row tilts 4u or 6u are below 9. The allowance .10 covers the total, even before the outer power a. The nominal six auxiliary opening charge in the first integral, before a, is η^768 exp(.10) M(4u)^(3/2). For one Boolean axis use η^768 exp(.10) M(6u) exp(u·344960), an upper bound including a possible deterministic row. All these factors are for protected tilted positions only. The remaining translations, including the binary cells, need no distributional hypothesis here.

## Fourier sum for the tilted low digits

Use the normalized absolute Fourier weights of exp((1025/1024)u w r²) on ℤ/32, r balanced. The constant weight is one. masses uses the same cosine intervals as e4.py, outward rounding the two possible signs of the real sum (the grid is cyclically even). At nonzero frequency of 2-adic valuation e=0,…,4 the magnitude of the tilted digit characteristic is at most respectively .66, .292, .215, .181, .033. In addition the bound for e+1 is the **square** of that for e, meaning the actual characteristic at e+1 is at most the square of the stated e bound. This follows by clip() and the sign formula, taking the upper endpoint for |θ|.

For a nonzero frequency vector of minimum valuation e, form its binary vector v after division by 2^e. For one donor put a=|Cᵀv| over the binary field. For e<4 the characteristic costs at most εₑ^a for that donor, εₑ as just tabulated. A singleton or mixed pair charges its odd site. For two odd sites, one sum or difference has exactly one additional factor of two, so pays for both. For e=4, if v has weight one then Cᵀv has odd weight. It cannot vanish after Pᵀ since that requires vanishing on every singleton and agreement on every actual packing pair. Pay .033 per donor in this case. For all supports of weight at least two simply use one. Thus for ζ the largest normalized Fourier weight at 16 the nonzero e=4 total costs ≤(1+ζ)^128−1−128ζ+.033^n·128ζ, n the number of donors.

For e<4 group v by periodicity h=2 for periodic, 1 otherwise and weight hr. Let N=128/h. Put q₀,q₁ for sums of the normalized coefficients over frequencies divisible by 2^(e+1) and of valuation e respectively at w=1. Use p₀,p₁ at w=2. The lift sum at v with hl single-weight sites costs

    q₁^(hl) p₁^(h(r−l)) q₀^(32−hl) p₀^(96−h(r−l)).

There are at most binom(N/4,l) binom(3N/4,r−l) such vectors. These prices decrease with l. Each donor maps the actual vectors injectively into vectors of weight ha for some a≥max(1,d_h/h−r) and a≡r mod 2, since its support has odd size. Here d_h is the applicable distance and periodic vectors are identified with their first half. For h=r=1 also use a≥31. The price εₑ^(ha) for this donor occurs at most binom(N,a) times. Multiply the lists in decreasing order and sum until any is exhausted. This bounds the coupled sum by the positive rearrangement inequality, directly by integrating levels since any intersection of superlevel sets has size at most the smallest cardinality. Overcounting the nonperiodic list by including all available weights is harmless. Apply with (strong,medium,arbitrary) and (strong,medium,arbitrary,arbitrary). Thus fee(step,3)^64 fee(step,4)^448 bounds the entire relative low price. No independence of donor transforms across v is assumed.

## Earlier opening and totals

Follow combine.md with 24 projected physical coordinates instead of 12 in J₃. The same 170 private triples prove the claim with 146 stalls after ≤25−k pivots and ≤k−1 independent new rows. The cost 2·4096·6 binom(768,24)·2·16⁻¹⁴⁶ is below 2⁻³⁹⁵. With this test, bias.md applies to all characters supported on ≤24 physical coordinates by the Boolean-vertex argument in combine.md. At a fixed earlier history, use its Hermite estimate through 950000 with nominal 705000. At x from 950000 through the indicated U cutoff, use the smooth majorant and iid moments of finish3.md and tail3.py, now with this **conditional endpoint** character bound, relaxed to 9/Q. Therefore

    Pr[U≥x] ≤ min_{m=22,24} (upmom(m)+(9/Q)1500000^m)/(x−826000)^m.

This is an unrestricted endpoint bound so it also bounds the regular subevent. Integrate by parts, using the left tail in steps of 500, for the remaining charge relative to exp(s·705000). This is U(s,cut) in fixed-point arithmetic. On a single Boolean axis retain the 1050000 cutoff and projected rank proof of finish3.md, costing 18(2⁻¹⁰⁰+2⁻⁵²)/Q above it. Below the cutoff the whole Boolean term is paid by .01 extra relative to the regular reference before endpoint averaging. The two charges include any coverage needed for ordinary versus degenerate opening faces.

For a regular endpoint above the specified cutoff use the **unconditional** donor comparison and 2⁻²¹⁰ character estimate of finish3.md with m=44. Thus the absolute price is at most

    2.1 (upmom(44)+2⁻²¹⁰ 1500000^44)/(cut−826000)^44.

The factor here uses the one-donor density ≤2 and the L2 selection comparison ≤1.01 at fixed S₂ before exposing the donor grid. The endpoint event depends just on this prospective Z₂ and the fresh point, so there is no L3 multiplier. If exceptional histories are charged by bounded-event comparison, exclude their common union first and charge ε once.

Finally use e4.md with b=a for the raw cost, g=.1 for rounding, H=135. The remaining sign exponential, raw trace charge and all suffix factors are as in prebits4.md, including the binary mean correction c. Write t for the raw sign coefficient before c. The checker confirms tc≤T. On the surviving earlier subprobability the expected centered sign exponential at tc costs at most exp(L) by interpolation with zero, using the single displayed assumption. This is applied **after** both the L3 opening estimates and all later grid comparisons, preserving any earlier history indicators used by the assumption. If a test in the assumption were to depend on a later opening or setup reading this application would require another justification. All earlier event comparisons of exceptional cost ε occur on bounded probabilities, before dropping their indicators.

In run, inner contains the four- and three-donor prices, opening grid density, the low grid itself and the Gaussian clipping price. main is M(4u)³ and add is the square of the corresponding one-Boolean price. With fixed containing the signed Markov exponent and the raw, rounding, binary and earlier moment terms, the ordinary majorant is

    exp(fixed) outside · inner^.9 · main^.45,

where outside contains the later grid factors, first-success price 40 and U integration including .01. The rational test compares its twentieth power to the remaining budget after the absolute exceptions. All formulas concern the same original response, with no new sampling or verifier conditions.
