# Joint price of all four low cells

Use [the same β = 81/80 and deletion as in (27)](residual.md#a-smaller-sufficient-moment-on-the-actual-proposals).
The following strengthens [the one-cell comparison](mask_moment.md).
It uses the true common masks across all four low cells, and it
does not require independent rows across the two groups below.

## Two marginal comparisons give one joint bound

Fix the request and any early data independent of the fresh L₂
proposal, before the comparisons. Fix an ordered pair i ≠ j of
physical columns. The low inputs in every X₂ row are the four
distinct positions t, t+512 for t = 171i, 171j modulo 512.
Use two disjoint sets of five rows each. They may be selected using
the fixed early data. On an event G before the L₂ proposal suppose
that for each set B separately, the subprobability of any tuple of
the 20 logical input cells before packing is at most Δ_B times its
probability on independent uniform digit grids.

Here is one way to construct such a bound. On each group's own
affine exposure take the distinct field readings producing the
cells. Let m_B count those readings and let d_B be the deficiency
of their scalar rank. For complete T₁ packets, m_B ≤ 2560 and
the possibly repeated readings of one word supply distinct planes.
Select independent words on the translation space and bound the
other digits by charging 16 per missing digit in the density.
If several selected planes use one missing word, count its
multiplicity in d_B for this purpose. Then one may take

    Δ_B = ρ²⁵⁶⁰ 16^d_B,      ρ = 2³²/q.

For example with no repeated words d_B is just m_B minus rank.
More precisely one may use any bound on the total digit multiplicity
of the omitted words after selecting a basis. If the deficiencies
vary over the exposures, take deterministic limits on G. A product
bound established separately on each group's own good leaves is
still an upper bound for the subprobability restricted to G. The
other group's leaves need not be affine on the first exposure. One
must pay the actual prior cost of the remainder, even if it has
rank zero.

Write L for the total low energy of the four cells on the retained
coordinates and Zₙ for one reference cell. Set D = d_B + d_C, with
multiplicities as above. The following holds for each pair and each
deletion. The table entries round **up** to thousandths.

| Cells | D = 0 | D ≤ 20 | D ≤ 21 |
|---|---:|---:|---:|
| E[1_G β^L] / Z₃₀⁴, with deletion | 5.296 | 5.842 | 7.479 |
| E[1_G β^L] / Z₃₂⁴, no deletion | 5.296 | 8.794 | 19.287 |

To prove it, use a tuple k of four frequency vectors. For row r
let φᵣ be its character averaged over **one mask acting on all four
inputs**. Take the absolute expectation of the character of the
entire response on G. As in (28) discard the other factors after
averaging the fresh masks conditional on the earlier history.
Cauchy-Schwarz on that history gives an upper bound of

    √( E[1_G ∏_{r∈B} |φᵣ|²] E[1_G ∏_{r∈C} |φᵣ|²] ).           (31)

For each factor separately the nonnegative integrand allows the
grid comparison. On its grid, orthogonality now requires
Pᵀ Aᵀ kₗ = 0 for all four frequencies l, with the **same** sum
A of two masks in one row. The five rows use independent sums.
Consequently if one component has valuation v then (30) bounds
(31) by

    min(1, ρ²⁵⁶⁰ 4^D Pr[v(A) ≥ 416−v]⁵).

Apply this at the smallest of the four valuations. For minimum
at least 400 bound by one, and for minima in [384,400), [256,384),
[128,256) and [0,128) use p₁₆, p₃₂, 2⁻⁹⁸ and 2⁻¹²⁹ respectively.
The four-cell normalized Fourier masses of these five classes are
bounded by C₀⁴, C(2)⁴, C(4)⁴, C(8)⁴ and C(16)⁴ from
[the packing calculation](mask_moment.md#frequency-bounds-from-the-actual-packing-map).
This formula applies even if every cap reaches one. Also take the
trivial peak bound C(16)⁴. [The integer check](mask_blocks.py)
encloses each term between adjacent multiples of 10⁻⁹ before
certifying the displayed upper bounds. No activation probability
or pass probability is multiplied into the result.

## An application over all tapes when T₂ has rank zero

This application checks that the earlier rank requirement and the
later rank are distinct. Use [the monomial request](residual.md#a-rank-zero-exposure-in-the-original-folds)
with ordinary query zero. Vary **all** root proposals, L₁ and L₂
proposals, points and the shared setup. Every root proposal passes
by disjoint slots. On exposure of the unrounded root images all
T₂ products are fixed, for every setup. Yet for every ordered
pair and deletion above the D = 0 estimate holds outside a common
exception of prior mass below 2⁻⁵⁰².

The two sign fields and the injectivity of short vectors on either
sign are as in [the marginal proof](../universal/marginal.md).
At row r, position k, the raw product index is

    8(r−15) + floor((k−448)/128).

This comes from the start at cell 15808. The offsets for t and
t+512 have five possible pairs. Thus only 15 unordered pairs of
offset pairs need a rank check. Distinct cells of one product are
distinct digit coordinates of the underlying words even when
those words repeat.

**Rows 16 through 20.** Their selected T₁ products use distinct
indices in a subset of 4 through 44, at most 20. The multiplier
row in X₁ at index u uses exactly the slots 6s modulo 256 for
which floor(6s/256) = u. Indeed the root response coefficients
are in [−2,2], so only the first of the six planes is active.
The polynomial in one such slot comes from a single root mask
expanded at stride 32 and shifted by one. Distinct slots use
independent root proposals. Each projection on a sign has point
probabilities at most 2⁻¹²⁸. The 41 signs and 87 rank bits are
recovered from the mask by positions of the two magnitudes and
their colex ranks, since binom(64,31) binom(33,10) > 2⁸⁷.
Short-vector injectivity preserves this bound on either sign.

Different classes of u modulo three have disjoint supports by
6s = 256u + slot. Within each class sort the rows by increasing
support size. At index l starting from zero the size exceeds l
by at least four, as checked on the 15 patterns. Conditional on
the preceding rows, at most l pivot entries determine an element
in their span. At least four remaining independent entries must
therefore be prescribed for dependence, at cost at most 2⁻⁵¹².
Full row rank on both signs makes these T₁ products jointly
uniform over the tape for the fixed root masks.

**Rows 24 through 28.** The selected indices are in 68 through
108. For each pattern observe just the root products touching
those X₁ rows. Their big slots are all distinct. The observation
fixes at most 130 of the 256 big tape slots used in T₁. Other
slots within the 256 remain independent uniform since each
observed product reads just one slot multiplied by X.

For each chosen index u there are at least 22 complete root
products among its 256 big cells. To bound the chance its
multiplier is dependent on a given sign, fix all observed root
products except these complete ones. The other multiplier rows
are then fixed. The relevant span in the 256 positions, including
the fixed coordinate axes, has dimension at most 130+19. Each
pivot big cell has at most 8²⁰⁴⁸ possible short values. Its sign
projection determines it. The full multiplier determines the 22
products by radix recombination. Under the original law these
products are independent and uniform since their source slots
are distinct. Hence the probability is at most

    8^(2048·149) / q^(2048·22) < 2⁻⁴⁰⁰⁰⁰⁰.

This counting step precedes conditioning on all observed root
products. After the observation, full rank modulo the fixed axes
makes the corresponding T₁ products jointly uniform from the
remaining setup. Both groups' costs together are bounded by
15 · 20 · 2 (2⁻⁵¹² + 2⁻⁴⁰⁰⁰⁰⁰) < 2⁻⁵⁰². No independent
redraw between groups or after testing rank was used. The
exception can be included once in the remainder of (26).
The above stock application uses the specific request, while
(31) and the deficiency formula apply to arbitrary requests.

## A limit on extending the comparison

Let the normalized peak of the projected four low cells be
K = β^(4·448·30) / Z₃₀⁴ > 2⁵⁶⁸. A single-row comparison by an
even power, as in (28), replaces the mask by a sum of an even
number of masks modulo 16. The probability this sum vanishes
is at least 2⁻⁵¹². Indeed the two independent half sums agree
with probability at least the reciprocal of the size of R by
Cauchy-Schwarz. Sign symmetry allows subtraction. On this atom
the comparison charges the translated peak. Thus even arbitrarily
many copies leave a charge above 2⁵⁶. Splitting into two groups
of four rows in (31) still costs at least K·2⁻⁵¹⁶ > 2⁵²
on the grid, from the exact opposite-mask atoms. Two groups of
five avoid both obstructions.

A related obstruction concerns **nonnegative** tests centered
at the maximum, with nonnegative Fourier coefficients, when one
bounds the whole translated test by two squared-character sums
using (31). For groups of sizes b,c, sum (31) against the
coefficients. In the squared-character integrals the mask
differences vanish with probabilities at least 2⁻¹²⁹ᵇ and 2⁻¹²⁹ᶜ.
To see the resulting floor rigorously, on the grid write the two
functions in the frequency sum as u(k)^b and u(k)^c for identical
independent row laws, where u(k) is a squared-character mean.
For equal sizes, the sum is exactly the expected translated test
under b mask differences. Its value on joint coincidence is the
peak. For unequal sizes, the square root gives u(k)^((b+c)/2).
Round the exponent up for a lower bound since 0 ≤ u ≤ 1.
The coincidence floor applies to this particular comparison
even with ideal independent row inputs.

* For the eight low and middle cells and at most 14 rows, the
  normalized peak is at least K² and the floor exceeds 2¹⁶⁸.
  In fact there are at most 14 rows that can provide complete raw
  T₁ inputs for the low cells alone. Row 29 lacks t+512.
* Adding all the high digits to that same type of centered
  majorant and allowing all 30 rows still gives a floor above
  2¹⁴⁰, since K² β^(15·14336·4/16−1125) > 2^(140+15·129).

The peak statements require majorizing the separate digit tests
on the full domain. These bounds do not apply to signed Fourier
cancellation, a capped test, or a bound on the actual attainable
support. In particular they are limitations of the auxiliary
comparison and give no lower bound for (27).

## What remains after paying for the low digits

Keep a fixed graph comparison as in [the pair test](residual.md#how-much-of-the-joint-mask-law-is-needed)
with s = 1167. Only enable edges with a comparison above costing
at most 6, or with another proved low bound of that size. Pay
the price of (18) in q₀ on the other parts as in (26). In
particular disable a whole comparison if certificate (25) or its
neighbor condition no longer holds. Pay any rank exception there
once. Enablement can further restrict the subprobability in each
low comparison, since its integrand is nonnegative. Use fixed
comparison rows where needed to justify that upper bound.

Let Lₖ and Mₖ be the projected low and middle energies in deletion
k and H* the undeleted high energy. Put a = 15/16. Use two
nonnegative scores for each ordered pair, zero off its edge,

    x = meanₖ β^Lₖ / Z₃₀⁴,
    y = meanₖ β^(Lₖ + Mₖ + a H* − 1125) / Z₃₀⁸.

Let S(u) be the sum of the 512² prior means, without dividing by
the number of pairs. The low payment established by (31) gives
S(x) ≤ 6 · 2¹⁸. For the aggregate estimate it suffices that this
hold on average. The full moment (27) would give S(y) ≤ 2³⁰.

The arithmetic-geometric mean comparison in (27), including its
integer calibration at h = 600, gives y ≥ 2¹⁶⁸ on a tested pair
with rᵢ+rⱼ > 1167. Indeed the unrounded sum exceeds 58300 and
Z₃₀⁸ = Z₂₄₀. Consequently it suffices to prove

    S(min(2¹⁶⁸, (y−512x)₊)) ≤ 2²⁸,                             (32)
    E q₀ < 2.45 · 2⁻¹³⁶ − 2⁻¹⁶⁰ − 2⁻¹³⁸.                    (33)

The cap applies **after** averaging over deletions. Pointwise, the
detected pair indicator times 2¹⁶⁸ is at most 512x plus the cost
in (32). Summing gives 512·6·2¹⁸+2²⁸ = 2³⁰, as required. This is
an alternative sufficient condition. It avoids an unbounded
payment on extreme proposals, at the cost of separately budgeting
the low score. It does not assert that (27) and (32) imply each
other.

[The Lean bridge](EntropyScope.lean.in) checks `block_cauchy` for
the two finite second moments, `moment_charge` for the capped
sum, and `equation_eighteen_of_moment` for the strict transfer to
(18) given the deterministic certificates, detection, low sum,
(32) and (33). The numerical, field and Fourier applications are
written deductions outside Lean. No unconditional field of
Retained.Estimates follows yet.
