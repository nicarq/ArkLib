# A sufficient test before drawing any L₂ mask

Keep the original prior and (D, M, U, T) of [(51)](band_rows.md)
and [(52)](joint_blocks.md). At fixed X₂, tape and points the
opening, image and bit ceiling gⱼ are known without reading a
fresh L₂ proposal. Let Cᵣ be the test below on those data.
For every request, without a rank or activity assumption,

    E[1_D M] = E[1_{D outside Cᵣ} M].                            (58)

The removed histories cost **zero** in (51). On them no fresh
proposal can both pass and miss the direct price limit. This
eliminates their contribution even before the other exceptions
in (54), (55) and (57). Their charges can still be applied to
the rest. In [(45)](band_fit.md) one uses this through the
strict-budget comparison, not by setting the original q₀ to
zero. Its separate inequality (33) remains necessary.

## A deterministic correlation bound

Let xᵣₜ denote the packed integer input polynomial in mask row
r < 30 and position t < 1024, including zero padding. Denote
negacyclic shift by S in dimension 128. From [Stock.response
and Stock.expanded](../StockSource.lean) the unreduced integer
coefficient vector on that position is

    yₜ = ∑ᵣ ∑_{a∈Aᵣ} εᵣₐ Sᵃ xᵣₜ.

Here Aᵣ has 31 distinct elements and εᵣₐ = ±1 by
[Stock.laterMask](../StockSampler.lean). The same support and
signs are used in every position. For d in [0,128) take

    Cᵣₛ(d) = ∑ₜ ⟨xᵣₜ, Sᵈ xₛₜ⟩,
    Bᵣₛ = sum of the 31 largest |Cᵣₛ(d)|,
    Q = 62 ∑ᵣ ∑ₛ Bᵣₛ.

For each fixed r,s,a, summing the inner products across t
**before** taking absolute values gives at most Bᵣₛ after
summing over b in Aₛ. Indeed S is orthogonal and S¹²⁸ = −I,
so the differences b−a give distinct d up to a sign on the
whole correlation. Sum the 31 choices of a and use wᵢ ≤ 2
to obtain

    ∑ₜ ∑ᵢ wᵢ yₜᵢ² ≤ Q.

This is where the shared proposal matters. Treating reactions
at different t separately can lose all signed cancellation.
The [checker](joint_raw.py) computes C by evaluating reversed
and forward polynomials at 2²⁸, multiplying and adding the
products across t. Each coefficient is bounded in absolute
value by 1024 · 128 · 16² < 2²⁷, so centered digits recover it
exactly. Subtract the wrapped coefficients. This takes at most
465 products of two 128-digit integers per position, skipping
zero entries. No enumeration over 30 mask words is involved.

## The joint price of the two upper digits

On passage a coefficient y lies in [−2184,1911]. Write m,h for
its signed middle and high base-16 digits as in Stock.digit.
Then

    (16 |m|−8)₊² + 42325 (h²−1)₊ ≤ y².                          (59)

Indeed 16 |m| ≤ |y|+8. For |h| ≥ 2, the first term is at most
14400 and |y| ≥ 256 |h|−136. At k = |h| the difference

    (256k−136)² − 14400 − 42325(k²−1)
      = 1 + (k−2)(23211k−23210)

is nonnegative. This single inequality permits charging the
two digits to **different columns** against the same total Q.

At column j let b be the combined weighted energy of the two
middle and two high cells. A pair of cells has weight sum 448,
with wᵢ = 1 on multiples of four and 2 elsewhere. Use a convex
function of b that is zero up to 448, linear between the knots

    (448(1+k²), 448 (16k−8)₊²),       k = 0,…,8,

and linear of slope 42325 after the last knot. Write C(b) for
its ceiling. To prove the lower bound on the charge, use any
supporting line (a(b−448)−448d)/c of this function before
rounding, with a ≥ 0, c > 0. At each letter

    a m²−d ≤ c (16|m|−8)₊²,      a(h²−1) ≤ c · 42325 (h²−1)₊.

Use the middle letter from one position and the high letter
from the other position specified by [the physical
layout](../columns.md). Multiply by wᵢ and sum. Taking the
maximum of all ten supporting lines and rounding up is valid
since the two summed integer charges bound every line. Each
position contributes once for each digit, so summing over
columns and applying (59) gives ∑ⱼ C(bⱼ) ≤ Q.

## Test and verification

Let lⱼ bound the two low energies. Use 14336 per low cell,
replaced by zero at positions where all inputs vanish. With
the saturated direct tables Vⱼ of [(25)](residual.md), test
whether some u ≥ 0 satisfies

    u Q + ∑ⱼ max_{0≤b≤57344}
      [Vⱼ(ceil(gⱼ/50) + ceil((lⱼ+b)/50)) − u C(b)] ≤ T.          (60)

Use integer b. Only b = 0 and the first b after each price
change need testing. On every passing proposal the left side
dominates U. The original implication D ⇒ U > T proves (58).
The arithmetic uses integer rates. The objective is convex
as a sum of maxima of affine functions. Checking neighboring
integers around a candidate certifies its integer minimum.

The [private Lean file](JointRawScope.lean.in) proves (59)
directly on Stock.digit in `raw_digit_estimate`. It proves
`raw_correlation` from the per-row shift sum bounds,
`raw_line_valid` for all ten explicit lines by kernel reduction,
and `raw_price` from the per-column comparison, layout
permutation, passage, total raw bound and (60). The applications
to negacyclic shifts, address layout and integer price tables
are written proofs with executable checks. The reduced
enumeration covers all 6400 pairs of signed weight-three
masks in dimension five with two shared positions. The actual
maximum is 2105 against 3138 by the 3 largest correlations,
3702 by all lags and 7302 by absolute input entries.

## Which dependence matters on the replays?

Run `python3 -B replay.py NEW_DIR --section band_pair` in the
original directory. At the two fixed prefixes below **only**
the pre-proposal data enter (60). The earlier masks, points and
tape are kept from the original replays. The unsigned bound
uses 62 times the sum over t of the squared sum of absolute
entries over r,i. The full-lag bound keeps all 128 differences
after computing the signed correlations.

| Prefix | Comparison | Q | u | Left side of (60) |
|---|---|---:|---:|---:|
| Shift | Absolute entries | 14690448330 | 40 | 1461513228676 |
| Shift | Full lags | 287133470 | 531 | 167070321429 |
| Shift | Largest 31 | 217965402 | 538 | 130153358671 |
| Dense | Largest 31 | 12300550760 | 52 | 1560047271324 |

At the shift prefix the 31-lag bound even suffices for
**any** pre-mask offsets up to 16200 with both low cells at
their full allowances. The ceiling is 497799485784 at u = 1924.
At 16250 the minimum over integer u is 500795048818. With all
lags the same transition occurs at 14050 and 14100.

There is a rate-independent obstruction to (60) on the dense
prefix and for the unsigned bound on the shift prefix. Insert
b = 29120 in every column. This uses 512 · 6451200 units of Q
and forces the left side above T at every nonnegative rate.
The indicated lower bounds are 1022167727995 and 975973202260
respectively. These b values need not be attainable by a
single shared mask. On the actual replayed proposals the
direct prices were 290099463690 and 170127810. This isolates
loss of the certificate. It supplies no lower bound on failure.

The remaining part of (51) includes prefixes with large raw
energy relative to the offset allowance and still needs the
joint law of actual price misses and enabled hits. Neither
earlier setup probabilities nor retained costs at later stages
are changed by (58).
