# A remaining joint estimate at any rank

The [missing-source obstruction](mask_sources.md#missing-sources-can-have-probability-one)
rules out relying on (38) as a prerequisite for testing a pair.
Retain [the original (25) and (26)](residual.md#how-much-of-the-joint-mask-law-is-needed)
with s = 1167. This note replaces the density and separate
moment assumptions by one bound on restricted low moments.
The new test applies before any information about rank. Its
numerical value on the unrestricted prior is open.

## One finite sum

Use the entire original History for each request. Keep the
original event that the ordered pair is enabled, with the same
q₀ convention as in (26). Let Rᵢ and Rⱼ be the full response
energies. Write L for the energy of all four low cells and
B for that of the four middle and four high cells, with **no
deletions**. Then Rᵢ+Rⱼ = L+B and 0 ≤ L ≤ 57344. Use the same
response extension on failure as in (27). If the two ceilings
in (25) sum to more than 1167 then

    L + B ≥ 50 · 1168 − 2 · 49 = 58302.

Use parts z with an upper bound b_z on B. An exact value of B
takes at most 114689 choices. It may be refined by any earlier
observation or rank class with the true mass of each part.
For one ordered pair put t_z = (58302−b_z)₊. Define

    p_z = Pr[edge, z],
    m_z(w) = E[1{edge, z} (w(L)−w(0))].

For each part choose a strictly increasing real function w on
the naturals. Use zero charge when t_z > 57344, p_z when t_z = 0,
and otherwise

    c_z = min(p_z, m_z(w)/(w(t_z)−w(0))).

It now suffices to prove the following for every request.

    ∑_{i,j} ∑_z c_z ≤ 2⁻¹³⁸,                                   (45)
    E q₀ < 2.45 · 2⁻¹³⁶ − 2⁻¹⁶⁰ − 2⁻¹³⁸.                       (33)

Use only graphs with the actual certificate and coverage conditions
of (25) and (26). The implication follows by summing the indicator
bound on each part. There is no conditioning on passage, no
division by p_z, and no new selection factor. [The Lean scope](EntropyScope.lean.in)
checks the scalar bound in `band_weight_bounds`, summation over
the actual History in `band_charge`, and the strict statement
for the original profile price in `equation_eighteen_of_bands`
assuming nonnegative q₀, certificate, layout, monotonicity, (45)
and (33). Its index types are generic. The stock interpretation
of the layout is a written application.

For 1 ≤ t_z ≤ 57344 the formula is sharp for bounding the event
L ≥ t_z from p_z and that one moment alone, among measures on
the whole integer interval. At a mean of w no higher than w(t_z),
mix zero and t_z. Above it mix t_z and 57344, using just t_z if
these coincide. This is a statement about the available summary,
not about attainability by Akita. The two-ceiling implication
itself can be strict.

Splitting parts and keeping the same upper endpoints cannot
increase the sum, since each subpart may use either the mass
or the ratio. Lowering an endpoint within its validity range or
selecting the cheapest proved rate per part can also only help.
In particular a fixed low value can be substituted directly and
a structural zero needs no inverse density payment. If L is
fixed below a positive t_z, the rate w(l) = β^l with increasing
β can drive that term to zero. These conclusions use neither a
joint digit density nor a uniform conditional bound at each earlier
history. They still require dependence of the two energies in
m_z. The follow-up problem is to **bound these restricted moments**
on the true law. Merely computing two marginal tables loses the
information required by (45).

## Comparison on reduced laws

[The checker](mask_bands.py) enumerates 625 affine laws on two
uniform inputs x,y modulo five. The low energy is x²+2y² on
balanced representatives. For the upper energy apply the same
test to a linear map of x,y translated by (1,2). Test total
energy at least 17. Use bases 5/4, 3/2, 2, 4, taking the least
charge for each part.

| Rank | Laws | Independent replacement too small | Exact B improves width three | Choosing rates improves 5/4 |
|---|---:|---:|---:|---:|
| 0 | 1 | 0 | 1 | 0 |
| 1 | 144 | 66 | 140 | 92 |
| 2 | 480 | 172 | 480 | 464 |

The charges with exact B bound the true joint tail in every
case. All 625 still have a strict gap. The results motivate
retaining B and choosing rates separately. They give no
estimate for stock inputs.

## What a proved source comparison buys

For parts satisfying the [joint source hypothesis](mask_weight.md#the-source-hypothesis)
one can use the full energies directly. Use exact B or finer
parts, β = 1+1/h, w(l) = β^l, Z = Z₃₂⁴ at that β. Take

    X = β^L/Z,    U = β^(B−1200)/Z,    K = 2^k ≤ β^57102/Z².

The 1200 is only a normalization. The full-cell test removes
the factor sixteen in the individual cap. For an exact B with
positive mass and 1 ≤ t ≤ 57344, write v for the conditional
mean of X on that part. The band price per unit mass is at most

    min(1, Z v/β^t) ≤ min(1, v U/K).

The first inequality follows from subtracting one from both
numerator and denominator below saturation. The same last bound
holds in the two endpoint cases. We may first refine by the
source observation and the fresh masks and use the edge submass
inside G. For an **upper bound on the sum over refined parts**
take the minimum on each such part over the whole of G instead.
Both unnormalized arguments of that minimum increase. If using
this proof, retain those refinements in (45). No assertion about
coarsening a minimum is needed.

Apply (36) and (40) to the full coordinates. Conditional on a
source observation the charge is at most

    12 g E min(K,U)/K + ε²/432.                                 (46)

The leading mass in the v ≥ 396 frequency class of (38) stays
below four for all the listed rates. The normalized masses C(s)⁴
now use 128 single weights in total. The checker bounds the six
terms with integer square roots at scale 2¹⁹². For each rate,
k is the floor of log₂(β^57102/Z²). The entries give the largest
missing digit count d meeting ε ≤ (5/8)2⁻⁷⁴ in this estimate.
A dash means even d = 0 misses that ceiling.

| h | k | b = 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 80 | 180 | — | — | 8 | 12 | 17 | 21 |
| 86 | 178 | — | 0 | 8 | 13 | 17 | 22 |
| 88 | 177 | — | 4 | 9 | 13 | 17 | 22 |
| 100 | 169 | 0 | 5 | 9 | 13 | 18 | 22 |

For example the 10-row h = 86 calculation allows a capped
upper mean of 2¹⁸, versus 256 with deletions in (39), with
different bases and normalizations. On an independent grid of
middle digits with H* = 1200 the uncapped mean is one for every
rate. For fixed k a sufficient mean averaged over ordered pairs
and observations on qualifying parts is

    A[g E min(K,U)] ≤ 2^(k−160).

Indeed 12 · 2⁻¹⁶⁰ + ((5/8)2⁻⁷⁴)²/432 < 2⁻¹⁵⁶ per pair on
average. If mixing rates, average the term divided by K and
keep its 2⁻¹⁶⁰ limit. All other parts must fit the same summed
budget, without using a fresh allowance on each class. The
reference and arithmetic comparisons do not prove a stock mean.
Even b = 9 needs at least 36 cells. For the inputs in (42)
at most 34 could be nonzero. The nine-row comparison therefore
also cannot cover their full prior.

## Recommendation

Use (45) directly with exact upper energies on histories missing
the source projection. Keep the actual joint law of all
nonzero inputs, before conditioning on the entire tape. Use
(46) only where a good projection can be proved. In particular
the single-slot family is a necessary test of **any** proposed
general comparison of m_z. An argument that discards that family
as a rare rank event cannot work. The need to handle those
parts and to pay (33) is the remaining obstruction to this
route to (18). No field of Retained.Estimates is discharged.
