# Which low cells have a uniform source?

For any input with **at least 905 active native blocks or 2267 active
native columns**, each of the 1024 low cells has the following bounds.
The same estimates hold on the covered groups of any input. A group
has 128 raw cells starting at (448 + 128a) mod 1024, with wrap, for
a = 0,…,7. Count a block or column once if any of its 2048-word
native entries is nonzero.

For a specified cell let X be its packed low energy divided by 224.
The reached mean of X is below **21.602**. These are upper bounds
on reaching X₃ with X at least the given threshold. Charge zero on
earlier stops. On partially covered inputs include the indicator that
the specified cell is covered.

| Threshold | Probability | Cut |
| ---: | ---: | ---: |
| 32 | .05754 | 30 |
| 38 | .00255 | 36 |
| 45 | .00001434 | 44 |
| 54 | 1.7·10⁻⁹ | 53 |
| 60 | 4.8·10⁻¹² | 59 |
| 64 | 1.3·10⁻¹⁴ | 63 |

These are single-cell estimates under the actual earlier folds.
They allow arbitrary dependence with the other setup readings.
[The earlier paired bound](../routes/paired.md) is stronger for
means of entire groups with a full product. The new estimate also
applies when only 128 scalar words at a time are available.

## Coverage before reading the setup

Use [the stock layout](../../StockFold.lean). A T₁ product at row t
supplies the 128 cells at 15808 + 128t, one in each raw column of
group t mod 8. At a returned root mask mark the following groups.

* Mark t mod 8 for each nonzero fixed X₁ row t below 65.
* The eleven big slots of active native block b start at 16768 + 11b.
  Mark t mod 8 for every row t below 109 touched by those slots.
  Also mark row 65 if its fixed half is nonzero.

These are the covered groups. Call the coverage full if a witness
is a fixed row or an active packet occupies at least two slots in
the row. The fixed half at 65 also suffices since its variable half
can only contain whole packets and a seven-slot end. Apply
[the individual T₁ comparison](../../universal/marginal.md) at this
root mask. It supplies a uniform product for full coverage and at
least any 128 words jointly uniform otherwise, except on leaves
of total mass below 2⁻³²⁰. Each packed cell uses 128 distinct words,
one digit of each, by [decompose and pack](../../StockSource.lean).
Choose the witness before setup. Its comparison never holds the
other products fixed.

For any active native column j, a zero root response in j fixes at
most one word of one active root mask after fixing the rest. A
nonzero short native entry is a unit on both field factors by
[the short-entry argument](../../universal/marginal.md), and the
[root mask](../../StockSampler.lean) recovers its 128-bit word by
colex ranking. On a pass the six digits recompose exactly. Thus a
nonzero response marks at least one group in

    S(j) = {floor((6j+i)/256) mod 8 | 0 ≤ i < 6}.

For nonzero input, reaching X₁ with all first 60 rows zero costs at
most 2⁻¹²⁸/(1−.0032792826) by [root admission](../../EarlyNative.lean)
and [first passage](../../OutputLaw.lean). For zero input X₃ is zero.

For simultaneous coverage choose one active j per distinct S(j).
There are only 16 sets. Outside reached mass below 2⁻¹²³, every
occupied set intersects the full groups. This budget includes the
marginal exceptions. The table gives necessary upper limits on
input counts if at most k groups are full or covered.

| k | Columns | Blocks, full | Blocks, covered |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 11 | 11 |
| 1 | 347 | 147 | 146 |
| 2 | 693 | 287 | 286 |
| 3 | 1034 | 426 | 426 |
| 4 | 1370 | 555 | 554 |
| 5 | 1673 | 672 | 671 |
| 6 | 1972 | 788 | 787 |
| 7 | 2266 | 904 | 904 |
| 8 | 2560 | 1024 | 1024 |

For each k-subset count columns whose S(j) meets it. Count blocks
whose required rows below 109 all lie in it modulo eight, requiring
two slots for full or one for covered. Maximize each count separately.
No rank enters. For example at least 427 active blocks force at
least four full groups. In the first table the column-count criterion
costs at most another 2⁻¹²³ for a tail or 64·2⁻¹²³ for a mean.
Both fit the displayed rounding.

## Sixteen consecutive low digits

Fix a covered cell, its witness, and the returned root mask. Consider
a fresh L2 proposal. At fixed earlier data and fixed other proposal
rows, write p for the law of m consecutive raw low residues in this
cell as the witness mask varies, m = 1 or 16. Extend the formula to
all proposals. The other rows translate p, leaving its squared
distance χ² = 16ᵐ Σₓ(p(x)−16⁻ᵐ)² unchanged. Thus this distance
depends only on the witness cell. Average over setup on good leaves,
dropping L1 passage. Extending the 128 field words to uniform digit
strings costs ρ = (2³²/q)¹²⁸ on this nonnegative test.

By finite Parseval, χ² is the sum of squared character means over
nonzero frequency lists λ modulo 16. Expand each square with two
independent L2 masks. On the digit grid the character average
vanishes unless the transpose of packing applied to the convolution
of the mask difference with the test is zero modulo 16. Transposing
negacyclic convolution reverses the mask with signs. Modulo two
this permutes the support positions.

Divide λ by its largest common power of two, 2ᵛ. Modulo two the
remaining pattern is a nonzero polynomial of degree below m up to
a shift. Let k be its multiplicity at 1. Multiplication by the
pattern in the ring modulo (X+1)¹²⁸ has kernel dimension k.
If v ≤ 2, the transposed packing output after division is zero
modulo four. Each singleton and each determinant-two pair therefore
has even input. The binary support difference belongs to a space
of dimension k. For v = 3 the transpose itself has kernel dimension
48 modulo two, so the preimage has dimension at most k+48.
At fixed first support the second is uniform among 2⁹⁸ distinct
supports. The two probabilities cost at most 2ᵏ/2⁹⁸ and 2ᵏ⁺⁴⁸/2⁹⁸.

There are 2^(m−1−k) binary patterns of multiplicity k, by writing
the polynomial in X+1. Each has 2^((3−v)m) lifts. Hence

    E χ² ≤ ρ m 2^(m−1) (2⁴⁸ + 2ᵐ + 2²ᵐ + 2³ᵐ) / 2⁹⁸.

For one site this gives mean total variation below 2⁻²⁵ by Cauchy.
For sixteen sites the square root of the bound is below .000031.
Neither claim conditions on L2 passage.

The [packing weights](../../columns.md) are 1 at multiples of four
and 2 elsewhere. The one-site estimate therefore gives mean at most
21.5 + 64·2⁻²⁵ on the fresh good measure. For the tails split the
cell into eight consecutive windows of sixteen. Let W be the weighted
mean square on one such window of independent uniform digits. For
cut c put H(x) = max(0,x−c). Jensen across windows and Cauchy against
the uniform law give

    E H(X) ≤ E H(W) + sqrt(E χ² · E H(W)²).

Divide by threshold minus cut. For both estimates multiply by at most
1/(1−.0047198061) for [L2 selection](../../EarlyAdmission.lean)
and add the discarded mass times the maximum test value.

## A missing group can still contain data

Use the zero query and one coefficient 1 at index 152·512·2048+1.
The only native entry is X at block 152, column zero. The opening
selects h = 0 and vanishes. The root response uses only its first
digit and always passes. The eleven T₀ slots start at row 72,
column 8. Rows 0 and 72 both mark group zero. All other rows below
109 vanish. Row 109 contains suffix data and has no comparison here.

Nevertheless group four receives the first sixteen low cells of the
L1 response at column zero. Only X₁ row zero contributes there. The
two expanded masks have odd support modulo two, hence are units
modulo (X+1)²⁰⁴⁸. Their product times X has an odd coefficient,
so at least one of those X₂ cells is nonzero on passage. An uncovered
group cannot be set to zero. The cell estimates leave the joint
middle, high and suffix contributions to L3 exhaustion open.

Run `python3 -I -B e.py` for the exact counts and inequalities.
The [weighted sums search](https://arxiv.org/abs/1303.4005) concerned
independent summands. No paper supplies a probability premise here.
