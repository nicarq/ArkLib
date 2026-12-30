# Recovering the L₂ signs from low energies

For [(73)](offset_structure.md) it is possible to keep the real
carries while discarding the individual low digits **as observations**.
At the highest attainable binary rank the 1024 low energies modulo
eight leave exactly two signed responses to check, related by
negation. At any lower rank the following test counts the whole
remaining set. It is an option for the label payment in
[(74)](sign_carry.md), sharing its 2⁻¹⁵² allocation. It does not
add another payment or change (75).

## The exact dependence

Fix earlier observations through X₂ on a leaf of [(71)](offset_tile.md),
then reveal all L₂ supports before the signs. The 930 sign bits s are
uniform on the original proposal law. For each unrounded letter put

    Yᵢ(s) = bᵢ − 2dᵢ,   bᵢ = ∑ₖ cᵢₖ,   dᵢ = ∑ₖ cᵢₖ sₖ.

Here c includes the negacyclic signs of all supported taps. For a
position t let Eₜ be its low digit energy with weights w = (1,2,2,2)
repeated. For each balanced low ℓᵢ = bᵢ − 2dᵢ − 16kᵢ,

    ℓᵢ² ≡ bᵢ² + 4(1−bᵢ)dᵢ   (mod 8)

since dᵢ(dᵢ−1) is even. Thus the difference Eₜ(s)−Eₜ(0) is
divisible by four. Its quotient modulo two is precisely the dot
product of s with the binary row

    Aₜₖ = ∑_{i mod 4 = 0, bᵢ even} cᵢₖ   (mod 2).

This is an equation for **aggregate energies**, irrespective of
sign changes of individual low digits. The row annihilates the
all-ones vector because every selected bᵢ is even. For the two
low cells of each physical column the rows are Aₜ + Aₜ₊₅₁₂ over
𝔽₂, up to the permutation j = 3t mod 512.

Choose independent rows of the observed system before signs. At
rank r every r-bit label z has probability 2⁻ʳ and exactly 2^(930−r)
compatible sign assignments, by translation of the kernel. This
includes r = 0. The entire label and the remaining kernel bits
share one proposal across all positions.

### Evaluating the two orientations

For any compatible s, flipping every sign gives −Y. It has
identical low energies, including all ties. If the digits of Y
are ℓ,m,h, put δ = 1{ℓ = −8} and η = 1{−m+δ ≥ 8}. The digits
of −Y are

    −ℓ−16δ,      −m+δ−16η,      −h+η.

This follows by recomposing the three terms. The first two
are in [−8,7]. Test the original high limit and passage on the
reversed response as well. Even identical low energies need not
give identical prices. Dropping one orientation would be unsound.

At r = 929 this is the full list. In general there are 2^(929−r)
such pairs per label. At reduced ranks do not replace a pair
average by a single arbitrary representative. The exact formula
for the mean of a nonnegative cost C on a label is

    2^(r−930) ∑_{s : As=z, s₀=0} [C(s) + C(1−s)],

where A now denotes the selected rows. The formula uses no
independence of carries and label. It still requires a bound on
the many labels, and on these kernel averages at low rank.

## Quantitative use in (73)

Keep J as in [(74)](sign_carry.md). Choose any nonnegative label
weights q of sum at most one before observing the signs. For each
s use C(s) bounding the mean of J on its remaining image fiber,
with the signed price and hit count as in (74). One may also take
zero on tuples excluded from the part being paid. Accept labels
where the displayed pair average is at most 2^(r−152) q(z).
Summing with masses 2⁻ʳ proves a cost of at most 2⁻¹⁵². At no
point are the signs conditioned on passage. As before one can
choose which test to use on the earlier leaf, or split its
allocation in advance across tests. Keep the full residual cost
everywhere else.

For example, with r = 929 no image gain is needed for any prescribed
family of up to 2⁷⁵⁹ independent-row patterns, including every
assignment with at most 238 disagreements with one causal forecast.
This covers all distributions of low magnitudes giving those
energy residues, at any upper energies. For r = 512 the corresponding
radius is 91. At r = 80 a single predicted pattern still needs
90 bits from the signed image test at the worst hit cap. At r = 0
no sign credit is available. These bounds are uniform implications,
not a claim that expensive histories have few such patterns.

## Stock checks and what fails under rank loss

Run `python3 -B diagnostics/sign_energy.py` from original. It
enumerates 10000 small signed instances, checking the congruence
and all fiber sizes, checks negation at all 4096 digit triples and
then regenerates the two stock prefixes from
[the sign and carry check](sign_carry.md). The following values
use the supports from 30 successive Random(69) words.

| Prefix | Rank on cells | Rank on columns | U | U after reversing all signs |
|---|---:|---:|---:|---:|
| [Replay](residual.md) | 929 | 512 | 75208853047 | 75248076077 |
| [Dense lift](joint_gate.md) | 80 | 68 | 409307275505 | 361447661344 |

The solver uses the highest set bit as each pivot and sets free
variables to zero. It reconstructs either the sampled signs or their
global reversal on the first prefix. On the second prefix it gives
U = 1017297938436 on the **same label** as the observed proposal.
This explicitly checks how selecting one arbitrary solution can
reverse the price decision.

On the first prefix the observed energy label therefore pays zero
for **both** possible continuations, with the stock offsets. This
rules out the [artificial middle changes](sign_difference.md)
for this support and label even without observing any individual
low. Recovering all 929 bits in this way still leaves 2⁹²⁹
different labels before they are observed.

On the dense prefix, all coefficients of row 25 are multiples
of eight. Changing any of its 31 signs keeps **all signed lows**
unchanged. With just that row made positive, U rises to
1014570846576, above T = 499200000000. There are 173388 hits and
the minimum enabled count if required is 162030. The other masks,
supports and earlier data are identical. This is a stock check
of why the remaining sign assignments matter. The dense prefix
is already covered by the [prior rank test](offset_structure.md)
on the last group. It provides no lower bound on (73) or on
protocol failure.

## Obstruction to using energy residues without the mask equations

Even with full window ranks, **every** list of 1024 low energy
residues modulo eight admits both cheap and expensive digit arrays
in the following relaxation. Keep identical signed lows and highs
between arrays and bound every expensive raw cell norm by the
corresponding cheap one. Use rounded offsets 506. This test drops
the convolution with X₂ after retaining the residues. It need not
preserve any given input, observation or support.

Start a cell with low magnitudes four on i mod 8 below four and
five elsewhere. Change k of the weight-one fives to fours,
0 ≤ k ≤ 7. The resulting energy 4592−9k gives any prescribed
residue. Put high one on the first 32 letters and zero elsewhere,
giving energy 56. The cheap middle is zero. The expensive middle
is −7, with at most one site changed to −6. Its energy is at least
224·49−2·13 = 10950.

Use the [rank construction](sign_difference.md#exact-obstruction-to-this-relaxation)
in each group, extending the second group by three windows to reach
global rank 128. Start with positive lows. If a new cheap window
is dependent, negate one low at a coordinate whose unit vector lies
outside the previous span. This changes it by −8 or −10 modulo 257.
Copy those exact lows to the expensive array, then if necessary
change a single middle from −7 to −6 there. This gives the required
increment 16. Both ranks extend and all residues are preserved.

Write y for the cheap integer cell. Its weighted squared norm is
at most 56·256² + 512·56·5 + 4592 < 3820000. The weighted sum
of its letters is at least 256·56 + 224·4 − 20. Changing all
letters by −112 changes the squared norm by 224·112² minus
224 times that sum. The possible single +16 adjustment adds at
most 2(32·149+256). The net change is strictly negative.

Every cheap R is at most 9296 and every expensive R at least
31070. By monotonicity and the integer tables, cheap U ≤ 7399457120
with no hits and expensive U ≥ 692007193360 with all 261632 hits.
The graph tests give a minimum 253440 if payment is required in
the latter case. The checker constructs both ranks for a seeded
residue vector and checks the price endpoints. The argument for
all vectors is the construction above. There is no inference about
D, P, the prior mass of these summaries or failure of completeness.

Consequently even the **exact marginal law** of these energy
residues cannot make an existential price comparison small under
this relaxation. At high rank use the actual affine solutions
and the balanced tie correction, with earlier offsets on the
same history. The unresolved estimate is the fraction of those
labels carrying an expensive pair, weighted by their directed count
and the mass of earlier leaves. A useful further bound must control
many labels together without giving them independent middle digits.

## Verification boundary

[SignCarryScope](SignCarryScope.lean.in) proves the integer square
and weighted congruences, the balanced reversal formula and the
uniformity of any surjective additive map on finite groups.
`sign_fiber_payment` uses the partition lemma of
[OffsetTileScope](OffsetTileScope.lean.in) and needs a bound on
**mean** charge per label and label weights of sum at most one.
It deduces the 2⁻¹⁵² charge without a pointwise hypothesis on
each sign assignment. The sign matrix, concrete ranks,
enumeration and numerical prices are external calculations. No
instance of the unrestricted residual bound is asserted in Lean.

The incremental check matched all prepared local module inputs against
the audited cache, rebuilt OverflowLaw and EntropyLaw and passed the
frozen comparator with the target open. The combined scope compiled
with warnings as errors. All 140 dependency reports including the
nine sign lemmas used only propext, Classical.choice and Quot.sound.
The original-module audit found no sorry or nonstandard axioms in
2854 declarations across 125 modules. The private scope checks are
separate from that sweep.
