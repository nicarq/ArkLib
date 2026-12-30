# How much common drift remains in the L3 count?

Use the honest three-proposal law in [OverflowLaw](../OverflowLaw.lean)
and the strict test [(51)](band_rows.md) for [(45)](mask_bands.md).
This is a replacement for the choice of earlier tests in
[mask_credit](mask_credit.md). It uses both of the first two later
mask draws and has the same overall cost. No rank assumption is made.

## Quantities on a history

Let Q be the weighted squared norm of the actual integer response
at L₁, before radix expansion. Use weights 1,2,2,2 repeating in
the 256 columns of length 2048. On admission its digits recompose.
For X₂ let xᵣₜ denote a physical packed cell of length 128 in row
r and position t. Form

    bᵣ = ∑ₜ xᵣₜ / 1024,         E = ∑_{r<15} ‖bᵣ‖²,
    c = ∑_{r<15} Mᵣ bᵣ,         d² = ‖c‖² / 128.

Mᵣ denotes negacyclic multiplication by the actual fresh L₂ mask.
Use ordinary Euclidean norms here. This c is the average over all
1024 positions of the first fifteen rows' contribution. It includes
all L₁ response digits and the first 3072 opening cells. Neither the
varying part of those rows nor the other fifteen rows have been
deleted from the actual response, passage, count or price.

With v=21/80, u=.99, L=52100·10⁶ and g=4.61 put

    a = u Q / (2vL) − 1.54 g,
    b = u d² / (v E) − g,     taking b = −g if E = 0,
    K = max(a,b,a+b),         t(s) = .694 s + 1.1.

Call a history extreme at K ≥ t(169). Otherwise use the largest
s in {32,64,96,128,152} with K ≥ t(s), or zero if none. Compute
A and the low RMS ceiling from the table algorithm of mask_credit
using this s. Use C and S of (65) at those values. Then with
m equal to the actual minimum directed count on D and zero elsewhere,

    E_prior m ≤ 2⁻¹⁴⁵ + E_prior[1_{K<t(169)} 1_{outside C}
                                  1_{outside S or m<65556} m].

All new tests can be set to zero off the earlier passing paths.
In particular it now suffices to bound the last expectation strictly
below 127 / 2¹⁴⁵. The remaining test still reads the genuine middle
and high digits, the opening, the image prices and coverage. This
does not pay (33) or change any first-passing or downstream factor.

## Why the costs add in K

Work on the original setup event of [anyhigh](../universal/anyhigh.md).
For fixed good setup, points and root proposal, exp(a) has L₁ mean
at most one. This is the determinant chord there, since the trace
is at most 128·1250·10⁶ ≤ 2·1.54 L and −log(1−u) < g.
One can use the integer response on all proposals or set the weight
to zero on failure.

Fix also L₁. The map from the first fifteen independent fresh mask
vectors to c has Gram trace 128 E. Every odd Fourier frequency has
squared operator norm ∑ᵣ |bᵣ(ω)|² with unnormalized evaluations.
Indeed on the unitary signed transform the map at a frequency is
just one row with these entries. Conjugate frequencies are distinct
and have equal squared norms, so the largest is at most 64 E.
For E positive use the [original mask proxy](../l3/shape.md)
and Gaussian determinant chord with squared operator bound 64 E.
The exponent in the moment is u ‖c‖² / (2v·64 E), and the log
moment is at most

    −(128 E)/(2·64 E) log(1−u) < g.

If E vanishes, c vanishes. In both cases exp(b) has mean at most
one over these masks at every earlier passing history. The conditional
bound is essential because E itself depends on the L₁ proposal.

Thus exp(a), exp(b) and exp(a+b) each have integral at most one on
the passing L₁ submeasure. The event K ≥ t(s) costs at most 2⁻ˢ
since exp(1.1)>3 and exp(.694)>2. Every mask needed to compute K
has row below 15. Every selected row in the low comparison starts
at 15 or later. Consequently at fixed setup this event can multiply
the **whole** translated Fourier bound for each group, by the
unused-row case of [credit_transfer](MaskCreditScope.lean.in).
No statement about independence given K is used.

The extreme event on good data costs at most 2⁻¹⁶⁹. With the two
setup exceptions the earlier charge is less than 2⁻¹⁶⁷. Adding the
54 group tests of cost 2⁻¹⁶⁹ and multiplying by 512·511 still costs
less than 2⁻¹⁴⁵. This makes the choice of s on a completed history
legitimate. Taking the better of two different six-test schemes
would require charging for both.

## Universal ceilings and the role of recomposition

Outside the extreme event, Q ≤ 3467009498484. More precisely,
whenever K < t(s) and E is positive,

    max(a,0) < t(s),
    d² < E (t(s) − max(a,0) + g) v/u.

For E zero only the first restriction is needed. The following
ceilings on d use no further tests of the history.

| s | 32 | 64 | 96 | 128 | 152 | 169 |
|---:|---:|---:|---:|---:|---:|---:|
| d below | 993 | 1331 | 1600 | 1829 | 1985 | 2089 |

To check them, put F² = ∑_{r<12} ‖bᵣ‖². By the
[physical layout](../StockFold.lean), the three packed digit
vectors l,m,h for each block lie at successive offsets 0,16,32
within a run of 48 cells, with the same local offset in [0,16).
Pack is linear. For the packed raw vector z,

    h = (z−l−16m)/256.

Sum within a row of 1024 cells after substituting this identity.
If the row contains n high cells, the absolute coefficient sum for
the remaining digit vectors is

    1024−n − (17n−2w)/256,

where w counts missing low partners plus sixteen times missing
middle partners, meaning partners before the start of the row.
Present partners have net nonnegative coefficients. Each packed
digit vector has norm at most √14336. Summing squares of these
twelve row bounds and taking the square root after division by
1024 gives at most 268. The raw summands use disjoint vectors
with total squared norm Q by the packing identity. At most 352
occur per row. Cauchy and the triangle inequality give

    F ≤ 268 + √(352 Q)/(256·1024),
    F² ≤ 12·14336,      E ≤ F² + 3·14336.

For j=floor(F), use j in the implied lower bound on Q and j+1
in the upper bound on E. The checker maximizes over all j.
Applying just E ≤ 15·14336 at s=169 would give a ceiling above 2600.

## What the tests distinguish

The following is a sensitivity calculation on the constructed
earlier rows in [(67)](joint_drift.md). Keep their low and middle
digits and their three opening rows. Change the high letter to
−k on the ordinary cells and to 1−k on the other eighth of cells.
These are numerical profiles, without a claim of reachability.

| k | Q | ceiling on d at s=169 |
|---:|---:|---:|
| 8 | 4248148230144 | excluded by Q alone |
| 7 | 3298348089344 | 744 |
| 6 | 2468807032832 | 1400 |
| 5 | 1759525060608 | 1724 |

Thus the unchanged earlier part of (67) can be charged in full
on the stock prior. At k=7 the raw energy alone is below its cap,
yet a common shift of RMS 1250 is excluded by the joint bound.
At k=6 the same numerical shift fits this comparison. The latter
calculation supplies no mask realizing such a shift and no lower
bound on price misses. The bound on d also places no direct
restriction on a shift whose average over positions is zero.

In the [zero residual image rank replay](residual_tape.py) with the
[second proposal](joint_load.md#A-rank-zero-check-where-the-previous-price-test-fails)
from Random(69), Q is 6279316835 and E is 76778677/262144.
The prefix-specific ceiling on d is 98 and the replay gives
9 < d < 10. It uses zero credit. With the first 60 and all
44 eligible late products, at u = 6660·10⁶ in (56), the ceiling
is 155723492232 instead of 191011502232 using just two early
and four late rows in (65). Both are below T. This replay tests
the arithmetic and the retrieval of the original fold values.

Run `python3 -B diagnostics/mask_drift.py` from original, alongside
`python3 -B diagnostics/mask_credit.py`. The checker uses integers and
rationals and enumerates 1728 small two-stage tests with dependent
second weights. The [Lean scope](MaskCreditScope.lean.in) proves
`drift_credit` given the two conditional mean bounds and the pointwise
threshold, and `drift_recompose` given raw recomposition. The
conditional weight calculation, physical layout, operator bounds,
and stock instantiation remain written arguments. The refreshed
incremental comparison still reports an open target. All 109 scope
reports use only propext, Classical.choice and Quot.sound. The
separate axiom sweep passed on all 2854 original declarations.

The next estimate needed for (45) must control the remaining price
misses at moderate Q and d. In particular, the varying part of the
response contributes to the middle digits even at d = 0. A useful
next experiment would retain the centered physical rows alongside c
and test the actual periodic middle energy under their shared masks.
No field of Retained.Estimates has been discharged.
