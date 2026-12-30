# Sign and carry constraints on the remainder of (73)

Keep J = L 1{outside A∪F} from [(73)](offset_structure.md).
I get the following payment on the same prior, for **any** request.
Choose the tests below in the indicated order. Let V be the union
of their accepted events. Then

    E[J 1_V] ≤ 2⁻¹⁵⁰.                                            (74)

The remaining sufficient hypothesis is

    E[J 1_{outside V}] < 4061 / 2¹⁵⁰.                            (75)

Indeed 4062 / 2¹⁵⁰ = 2031 / 2¹⁴⁹. No surviving history is reweighted.
Keep the common tape, three original fresh proposals, earlier pass
indicators, coverage, q₀, graph constraints and minimum ordered count
inside J. Payment precedes nonce selection. This leaves (33), all
first-passing laws and the retained L4–L6 costs unchanged.

## A parity test that allows every sign and higher carry

In each [group](joint_masks.md) of n positions use the N = n−4
successive differences of the actual four-position sums. Each gives
128 bits

    Bₜ = Wₜ₊₁ − Wₜ = Yₜ₊₄ − Yₜ  (mod 2).

Choose at most one [eligible pair](joint_sources.md#selecting-two-sources)
of whole T₁ products on distinct rows for that group after the root
word and points, **before setup**. Skip this test without a pair.
Predeclare one forecast for B. It can use all earlier data including
other rows, the actual tape, offsets and the other 28 mask words,
provided the two selected L₂ mask words are fresh. Use the event of
at most h Hamming errors, taking (N,h) = (60,175) or (124,561).
With forecast zero this includes any period-four pattern of absolute
low digits, after arbitrary individual signs, middle and high digits,
even changes of the lows preserving parity, and up to h changes of
the difference bits. It covers the entire free-sign family at the
[end of the previous comparison](offset_structure.md#what-the-remaining-estimate-needs)
whenever one group has an eligible pair. No claim of reachability is
needed. This test does not infer low energy from low rank.

### Counting two draws

Use the [one-pair marginal comparison](offset_structure.md#two-correlated-sources-and-no-image-test)
with exceptional mass below 2⁻¹⁷⁷. Let p be conditional success over
the two fresh words with all other data held fixed, set to zero on
the exception. Earlier failures can also pay zero. In E p² take two
independent copies of these two words on the **same** earlier data.
If both pass the forecast, their output difference has Hamming
weight at most 2h. Both forecast and unselected rows cancel.

Work in R = 𝔽₂[X]/(X¹²⁸+1) = 𝔽₂[a]/a¹²⁸, a = X+1. Let d be 128
minus the smaller a-adic valuation of the two mask differences,
giving zero the valuation 128. Signs disappear modulo two.
For d ≤ 12 both differences belong to the ideal (a¹¹⁶) of size
2¹². Given the first pair, each second support thus has at most
2¹² choices among the 2⁹⁸ equiprobable colex supports. All signs are
allowed. This part costs at most **2⁻¹⁷² E p**, keeping the first
success. Bounding it just by 2⁻¹⁷² before taking a square root would
lose too much.

For d ≥ 13 fix the four words. After cancellation drop the other
restrictions and use the marginal comparison with two independent
complete radix grids at density ≤ 1.001. This comparison would not
follow after conditioning on the other rows. Hold the second grid
fixed, numbering products so the first multiplier has valuation
128−d. In that full grid all logical letters in these positions
are distinct independent digits, including planes of the same
word. Holding the first four cells fixed, successive differences
four positions apart are independent uniform bit vectors by forward
substitution. Each resulting output is a translate of an image of
dimension

    D(d) = rank over 𝔽₂ of Stock.pack followed by reduction modulo aᵈ.

Indeed the multiplier is a unit times a¹²⁸⁻ᵈ with kernel (aᵈ).
Both summands are in (a¹²⁸⁻ᵈ), so each output is periodic with
period q the least power of two ≥ d, since Xᑫ+1 = aᑫ. Choose D(d)
independent coordinates within one period. Their bits are uniform
and each occurs 128/q times. The use of the other summand here
requires only its membership in that same ideal.

The checker evaluates each column of pack in the a basis using
the parity of binomial coefficients. D is nondecreasing by projection.
For m = 128/q and D the left endpoint rank, the probability bound
including the grid comparison is

    1001/1000 · 2^(−ND) ∑_{j≤⌊2h/m⌋} binom(ND,j).

| d | D | m | bits saved at N = 60 | bits saved at N = 124 |
|---|---:|---:|---:|---:|
| 13–16 | 13 | 8 | 543 | 930 |
| 17–32 | 16 | 4 | 543 | 824 |
| 33–64 | 17 | 2 | 350 | 351 |
| 65–128 | 33 | 1 | 652 | 629 |

These are floors checked by integer comparisons. The worst bound
is below 2⁻³⁵⁰ in both sizes. Increasing h by one fails this
particular sufficient comparison. Average over masks, without a
union over d. Thus

    (E p)² ≤ E p² ≤ 2⁻¹⁷² E p + 2⁻³⁵⁰,
    E p ≤ 2⁻¹⁷² + 2⁻¹⁷⁵.

Restore 2⁻¹⁷⁷ for the exception per group and multiply by nine
and 512·511. No independence of groups, ranks or prices is used.

## Recovering signs with the true carries

The second test needs no eligible products. After X₂, before drawing
the L₂ masks choose b rows and b observations of the response. An
observation can be a position, a difference four positions apart
or any fixed integer combination of positions. Fix the unselected
mask words. In each observation subtract their contribution. If all
selected input polynomials there are divisible coefficientwise by
2ᵛ, divide them and the adjusted observation by that common factor.
Use exact integers. For v ≤ 6 the residue modulo four after division
can be read from the original balanced low and middle digits since

    Y = ℓ + 16m + 256h,     ℓ,m ∈ [−8,7].

Subtract the unselected terms and form combinations **before**
division. For larger v use the entire integer. With coefficient
eight the outcomes +8 and −8 both have low digit −8. Their middle
digits distinguish them. Keeping the actual carry is essential.

Suppose the resulting b by b polynomial matrix evaluated at X = 1
modulo two is invertible. Then it is invertible over R. Its
determinant has constant term one in a, hence is a unit by the
finite geometric series. The 128b observed parity bits u therefore
identify the b supports. Given these supports, subtract the adjusted
observations from the all-positive responses and divide by two.
Modulo two this is the same linear map restricted to the 31b
support columns, applied to the negative sign bits. It has rank
31b. Read any deterministic independent 31b output coordinates v′
chosen from the supports. Together u and v′ determine all selected
mask words and hence every remaining carry. In particular a
[common artificial middle change](sign_difference.md) preserving
all lows is impossible at b = 30 with unscaled observations on the
same X₂. This conclusion is about a fixed earlier history.

### Pay jointly with the offsets

Partition the earlier prior before the selected masks, using
[affine leaves](offset_tile.md) through X₂. All choices of rows,
observations and forecasts must respect this partition. One can
always expose the full tape for a deterministic price test. Choose
one of the following label laws on a leaf.

| Label | Length | B with each label of probability ≤ 2⁻ᴮ |
|---|---:|---:|
| u | 128b | 98b |
| u followed by v′ | 159b | 129b |
| v′ after fixing supports | 31b | 31b |

The sign-only partition may expose supports before choosing the
sign forecast. The other two laws must leave the selected supports
fresh. No passage or final price is used to condition these laws.

Let q be a nonnegative assignment on labels of total at most one,
fixed before their draw. For each proposed tuple let C bound the
mean of J on its remaining image fiber. One can take H, the
actual number of ordered hits fixed by X₂ and the masks, or the
constant 512·511. With k bits from the signed test (71) one can
take H min(1,1.001 · 2⁻ᵏ), using H in the pointwise comparison
there. The test for k can depend on the drawn tuple, before
observing the remaining images. At image rank zero simply use
the exact prices, retaining H when no saving is available.
At b = 0 the label is empty and contributes no gain.

Accept a tuple when C ≤ 2^(B−152) q(label). Its total contribution
after averaging over labels and all earlier data is at most 2⁻¹⁵². Indeed for each label the
conditional bound holds for every accepted tuple with that label,
and its mass is at most 2⁻ᴮ. The same proof works when the leaf
uses a mixture of forecasts with fixed weights of sum at most one.
One cannot search forecasts after seeing the tuple for free.

For a binary forecast using only previous bits, the error string
determines the label by recursion. Put q uniform on error strings
of weight at most r. With H = 512·511 and no image savings, these
are the largest r for each individual choice. A dash means even
one label exceeds the allowance with this cap.

| b | supports | joint | signs |
|---:|---:|---:|---:|
| 0 or 1 | — | — | — |
| 2 | 3 | 15 | — |
| 7 | 124 | 191 | 8 |
| 22 | 542 | 777 | 148 |
| 30 | 769 | 1093 | 238 |

With b = 1 and one exact joint label, 41 bits from (71) suffice.
The two tests together cost at most 235699/262144 of 2⁻¹⁵⁰.
This proves (74) with no lower bound on any rank.

One may instead use the [low energy equations](sign_energy.md) for
the sign label. They permit a direct average over the orientations
of a response with the true balanced carries, including at deficient
rank. This uses the same label allowance once.

## Checks and limits

Run `python3 -B diagnostics/sign_carry.py` here. It checks the
binomial comparisons, all 16 binary masks on all 16⁴ length-four
grids for a reduced stride-one version with singular packing, and
the ±8 carry example under shifts from −256 to 256. It regenerates
two stock prefixes, uses 30 Random(69) words, and checks the full
binary maps, tapped signed convolutions and independent sign bits.
The raw forecast is parity of the low pattern of energy 10000.
The difference forecast is zero. Sign forecasts use zero for the
chosen all-positive residual bits.

| Prefix | Observations | b | Support errors | Sign errors |
|---|---|---:|---:|---:|
| [Rank-zero replay](residual.md) | raw | 30 | 1887/3840 | 479/930 |
| Same | four apart | 30 | 1910/3840 | 486/930 |
| [Dense lift](joint_gate.md) | raw | 22 | 1461/2816 | 337/682 |
| Same | four apart | 22 | 1297/2816 | 332/682 |

The measured errors exceed the simple forecast radii. These are
examples of label behavior, not estimates of the residual mass.
The binary rank differs from window rank over the rationals and
from residual affine image rank. Even exact mask recovery alone
says nothing about how many labels have expensive prices.

[SignCarryScope](SignCarryScope.lean.in) verifies the balanced digit
identities, the conditional second-moment implication, the finite
label payment and the strict budget implication. The stock grid,
rank and eligibility arguments above are mathematical deductions
with numerical checks. The scope does not instantiate these
hypotheses on the stock prior or prove (75).
