# Charging ordered hits with dependent parity bits

Use the original prior, required payment event D and optimal graph
of [(51)](band_rows.md). Let hᵢⱼ indicate a hit, enabled in that
graph on D, and be zero elsewhere. Take Rᵢ+Rⱼ = L+B as in
[(45)](mask_bands.md), with four low cells contributing to L.
Write m = ∑ hᵢⱼ. The following comparison is valid for **every**
input. P is a common event on the earlier raw sources. Cᵢⱼ is a
choice of tests for the ordered pair. Both are specified below.

    E m ≤ 2⁻¹⁴⁷ + E[1_{outside P} ∑ᵢⱼ hᵢⱼ 1_{outside Cᵢⱼ}].    (63)

This removes a portion of the needed count, including the forcing
event of [(62)](joint_gate.md), even at zero residual image rank.
The missing inequality for the remaining term in (63) must still
leave room below 2⁻¹³⁸ after all charges. No part of (33) is
paid here. The argument uses a single honest fresh proposal at
each stage with the actual shared tape and no renormalization.

## One masked cell

Let x be a uniform grid of 128 independent digits modulo 16,
P₀ the [stock packing map](../StockSource.lean), M any one of
the original mask words acting by negacyclic multiplication,
and a any fixed vector modulo 16. Put

    Y = M P₀ x + a,     L(Y) = ∑ᵢ wᵢ [Yᵢ]²

with balanced reduction and wᵢ = 1 if 4 divides i, 2 otherwise.
For β ≥ 1 define eₖ and oₖ to be the averages of β^(k u²) on
the even and odd balanced letters respectively. Write
uₖ = (eₖ+oₖ)/2, aₖ = (eₖ−oₖ)/(eₖ+oₖ). Then

    E β^L(Y) ≤ H(β),
    H(β) = u₁⁸ u₂²⁴ ((e₁²+o₁²)/2)¹² ((e₂²+o₂²)/2)³⁶.          (64)

The right side is the exact price of eight single letters
of weight one, 24 single letters of weight two and 12 and 36
independent pairs of the two weights. The two letters of
each pair share one random parity. The mask can mix all 128
letters. The comparison needs no randomization of the mask.

### From packing to two disjoint coordinate sets

Modulo 16 the image of P₀ has every even vector by the 48
determinant-two pairs. The parity constraints are equalities
within the pairs. M is invertible modulo two by its odd support
and the identity X¹²⁸+1 = (X+1)¹²⁸ there. Invertibility lifts
modulo 16 by the geometric series for a multiple of two.
Conditional on the output parities, the higher bits are
therefore independent uniform. The parities are uniform on a
translate of the binary image. Its orthogonal complement D₀ has
dimension 48. It is obtained from the packing checks by a
binary cyclic unit W, the inverse transpose of M.

We show that D₀ has **two disjoint sets of 48 coordinates**,
each determining the vector and each including at least twelve
positions of weight one. Work in the binary ring of length
128 and write Y₀ = 1+X³². Use the unique expansion in powers
0,…,3 of Y₀ with coefficients of degree below 32. Multiplication
by W preserves the first nonzero layer and acts there by
the invertible length-32 cyclic map G = W mod Y₀. At the
following layers there may be contributions from lower layers.

Group a vector into 32 quadruples at i+32j, 0 ≤ j < 4.
Before multiplication by W the packing checks are exactly

    (0,p,0,p) for i < 16,       (q,r,r,q) for i ≥ 16,

with independent binary parameters for these different indices.
This follows by pairing sites k+16j and k+16(8−j) for k < 16,
j = 1,2,3. Every quadruple has even sum and hence layer zero
vanishes. For an even quadruple (x₀,x₁,x₂,x₃) the next layers
are b = x₀+x₂, c = x₀+x₁ and x₃. Thus before W the first two
nontrivial layers are (0,u) and (v,u) with u = q+r and v = p,
each a 16-bit vector. Given those, the last layer varies over
a translate of (0,s) with arbitrary s. After W the two layers are

    b = G(0,u),      c = G(v,0) + T u

for some binary linear T. At fixed u,v the last layer varies
over a translate of G(0,s).

For each orbit choose either cᵢ or cᵢ+bᵢ so that these 32
selected bits determine u and v. Here is a constructive proof.
In an injective binary linear map, replace one output which
is the sum of two linear bits by either summand, keeping
injectivity. If neither worked, take a nonzero kernel vector
for each replacement. Both vectors give one on the original
output and zero on every other, so by injectivity they coincide.
Both summands would then vanish, a contradiction.

First apply this rule one row at a time to b+G(v,0), which
is injective. The selected b entries alone recover u, by
testing v = 0. Now replace the selected G(v,0) entries by c.
Injectivity remains since u is known. Replace each selected b
entry by c or c+b using the same rule. This proves the choice.

Take the first coordinate set initially to contain sites
0,1 of each quadruple where c was chosen, and 1,2 otherwise.
Take the second set to contain the complementary sites.
The sum within either pair is the chosen bit. Each set thus
determines b,c, and one observed bit per quadruple now suffices
to recover every x. In the eight light quadruples (i divisible
by four) the eight sums are independent. On their joint kernel
there are at least four more independent light readings.
Indeed restrict further to u=v=0. The four sites then coincide,
with values G(0,s). The length-32 multiplier has odd weight.
Choose a residue class modulo four of odd weight. The four
input sites in [16,32) with the opposite residue give four
independent shifts on the eight light positions, since an
odd-weight length-eight cyclic polynomial is a unit. In each
of the two sets choose twelve independent light readings
and extend them to 48 independent readings inside that set.

### The moment calculation

We have 0 ≤ a₁ ≤ a₂ ≤ 1. For the middle inequality put
E(t) = ∑ t^(j²) over the even digits and O(t) over the odd.
In E′O−EO′ every coefficient in powers of t−1 is positive.
The [checker](joint_parity.py) verifies the minimum coefficient
is 30 by the binomial expansion. Thus E/O increases from one,
and a₁,a₂ use t = β, β² respectively.

On a parity vector y the conditional moment is

    ∏ᵢ u_{wᵢ} (1 + (−1)^yᵢ a_{wᵢ}).

Expanding and averaging, a monomial has zero sign mean unless
its indicator vector belongs to D₀. Pair the other parities by
adding any image vector with odd dot product. On D₀ bound
the sign by one. Divide out the u factors. The remaining sum
over D₀ is bounded by the sum of products on just the two
disjoint determining sets since all a are in [0,1]. Twice a
product is at most the sum of the two squares. On either set
the 48 bits run once through all assignments, giving a sum of
squares at most (1+a₁²)¹² (1+a₂²)³⁶. Restore the u factors
and use uₖ²(1+aₖ²) = (eₖ²+oₖ²)/2 to obtain (64).

## The pair tests Cᵢⱼ

Use the following procedure at most once per table row for
each ordered pair. Use any earlier common observation for that
row and keep its actual probability. Choose r disjoint groups
of n low cells of the four. For each group one may now refine
the observation separately. Fix all mask words, with a single
word per row as in [Stock.laterMask](../StockSampler.lean).
These are fresh proposal words and may be sampled before the
tape. Do not condition a marginal on any other group's success.

At each cell keep one packed donor. Require that the logical
digits across those n donors on the tested submeasure be
dominated by ρ^(128n) 16^d times their independent grid law,
where ρ = 2³²/q. This is true, for example, on an affine
observation with distinct logical digits and d digits belonging
to omitted field words after selecting a basis. A field word
used in more than one plane pays by omitted **digit**. No
minimum rank is required. If the cost is too high, leave the
pair in the residual.

For each group prescribe a list of at most 2^k possible vectors
of offsets from all other inputs modulo 16. The list must be
fixed before inspecting the donor values on that comparison.
Different entries may agree. The actual offset may depend on
the donors and the chosen entry may depend on the whole history.
This condition includes a fixed translate at k = 0. For
instance, one unknown 128-bit logical cell in the compression
pieces of [Stock.suffix](../StockFold.lean) needs at most
k = 128 when all other offsets are fixed. This counts the
nonlinear result without conditioning the affine law on it.

Put the history in Cᵢⱼ for this row when **all** its groups
qualify with the actual offsets in their lists and B ≤ b.
Require 4d+k at most the last column for each group. Take the
union over the rows. The rate is β = 1 + a/10000.

| n | r | b | a | Group threshold | Grid bits including density | Allowed 4d+k |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 26000 | 180 | 32302 | 173 | 3 |
| 4 | 1 | 24000 | 210 | 34302 | 229 | 59 |
| 4 | 1 | 22000 | 238 | 36302 | 293 | 123 |
| 4 | 1 | 20000 | 268 | 38302 | 365 | 195 |
| 4 | 1 | 18000 | 300 | 40302 | 446 | 276 |
| 3 | 1 | 17000 | 232 | 26966 | 211 | 41 |
| 3 | 1 | 14000 | 294 | 29966 | 323 | 153 |
| 2 | 2 | 20000 | 268 | 19151 | 182 | 12 |
| 2 | 2 | 19000 | 283 | 19651 | 202 | 32 |
| 1 | 4 | 12500 | 410 | 11451 | 180 | 10 |
| 1 | 4 | 9250 | 490 | 12263 | 231 | 61 |

If the pair hits on this event, at least one of the groups
has energy at least t = ceil((58302−b−14336(4−nr))/r).
Use (64) on its grid with the actual fixed masks and each
listed translate. The sum of their Markov bounds is at most

    2^(4d+k) ρ^(128n) H(β)^n β^(−t) ≤ 2⁻¹⁷⁰.

The grouping is chosen before exposure of the values it tests.
Other restrictions, including the upper-energy restriction,
are dropped only **after** the deterministic implication.
There is no independence of the upper energies or of different
groups in the bound. Even a shared mask on all n cells is valid
because grid independence is used with the mask already fixed.
Summing over r and over rows costs at most 19 · 2⁻¹⁷⁰ per pair.

For b = 26000 the [all-even comparison](joint_grid.md) using
a = 154 gives 143 bits per group on the same exponential test.
The [80-pivot comparison](../universal/mixedpair.md) with a = 168
gives 159 bits. Formula (64) gives 173 bits with a = 180.
Independent unrestricted output digits would give 174 at this
rate but would miss the parity correlations. The rates were
prototyped separately. No optimality of a rate is assumed.

## A common exclusion P on the actual prior

Use the [actual separate T₁ comparisons](../universal/marginal.md)
for any fixed input, ordinary query and passing root proposal.
Include their common failure in P at cost below 2⁻³²⁰. On the
good submeasure consider **every** location t in every raw
product v < 109 which is eligible, meaning its comparison is
the moving one. No structural zero is treated as uniform. There
are at most 109 · 128 locations, including both parts of a
wrapping group. Each one uses 128 distinct field words even
in the eight partial cases. At no point do we condition on
all other entries of X₂.

Write x for this one logical cell. Put in P any occurrence
of L(M P₀ x + a) at or above the threshold on one of the
following lines. In the fresh column M is the actual proposed
mask. In the uniform column allow **every** possible mask in
that row. In both, a ranges over every length-128 vector of
the indicated ordinary period, using at most 4 times the
period in bits. Shifts are modulo 16. The two a-rates in
the table use the same denominator 10000 as above.

| Period | Fresh threshold | Rate | Bits | Uniform threshold | Rate | Bits |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 11700 | 431 | 194 | 13400 | 727 | 326 |
| 8 | 12200 | 491 | 227 | 13650 | 837 | 352 |
| 16 | 12600 | 540 | 256 | 13900 | 1000 | 383 |
| 32 | 13350 | 704 | 321 | 14300 | 1900 | 451 |

One additional family with at most 2¹²⁹ offsets can use the
fresh threshold 13350. It may depend on all proposal words,
the fixed input and points, but must be specified before the
setup. This allows for example any shift created by an unknown
packed binary cell with its own fresh mask, plus an unknown
constant 0 or 8. Other rows may be arbitrary when testing
whether their realized sum is in a family.

The integer bounds follow from ρ¹²⁸ H(β) β^(−t).
Pay for the shifts and, in the uniform columns, the 129 bits
of the whole mask. Each of the nine tests per location costs
at most 2⁻¹⁹⁰. Hence Pr[P] < 2⁻¹⁷². This is an unconditional
bound over the fresh setup and proposals. Dropping the earlier
L₁ success indicator for a nonnegative test of T₁ is valid
because X₁ and T₁ precede that proposal.

In particular, every clean position in [(62)](joint_gate.md)
has a nonzero raw product v from 76 through 84, with output
low energy 14336 for all masks. It lies in P already with
offset zero. Even just the occurrence in any eligible location
of a packed input identically −8 has a stronger bound. A point
of the packed grid modulo 16 has mass at most 2⁻⁴⁶⁴ by the 48
pairs. Its entire contribution to (51), across all such
locations and **including** the common failure, is at most

    512 · 511 (2⁻³²⁰ + 109 · 128 · ρ¹²⁸ 2⁻⁴⁶⁴) < 2⁻³⁰¹.

That is an alternative bound on the exact forcing mechanism.
The larger P allows near-maximal responses and contributions
from other rows. Neither argument relies on how the setup was
later exposed to obtain (62).

Finally sum the pair bounds and the common P charge, using
at most 512² ordered pairs. This gives (63) since
512² (19 · 2⁻¹⁷⁰ + 2⁻¹⁷²) < 2⁻¹⁴⁷. Other tests can still be
applied to the remainder with their original payments.

## Reproduction and limits

Run `python3 -B replay.py NEW_DIR --section band_pair
--section adjacent_products --section mask_moment`.
The integer arithmetic compares exact powers with common
denominators. On eight sites the signed expansion was checked
against direct enumeration for every binary cyclic unit and
translate. In 30720 of 32768 tests the moment bound was strict.
At sixteen sites all 32768 units passed the constructive split.
The implementation also checks the packing identities and 102
decoded stock masks. These replays test the algebra, which
is proved for arbitrary units above.

[The private Lean checks](JointParityScope.lean.in) prove
`choose_bits` and `adjacent_choice` from the binary linear
hypotheses, `bit_square_sum`, `parity_projection` and `bit_pair`
for the weighted sum given the determining coordinates and
pointwise comparison, `covered_pair` from the list, moment and
hit hypotheses, and `pair_after_parity` from the per-pair and
common bounds. The ring layers, light-coordinate count,
character expansion, grid application, thresholds and physical
interpretation are written proofs with external checks.

The hard remainder includes interactions of active cells with
offsets of high conditional complexity and large upper energies.
In particular the estimates do not permit treating arbitrary
other rows as fixed on a good marginal. The original
first-passing law, (33) and the four fields of
[Retained.Estimates](../RetainedBudget.lean) are unchanged.
