# Independent raw products still require information about the other rows

Use the direct test U and the minimum ordered count M of
[(51)](band_rows.md). Use one primary group with k = 0,
no wrap cost and **no selected image words** in [(18)](relations.md).
For the coverage event retain the original abstract predicate.

Consider an attempted upper bound uniform in the following data.

* Grant even the joint independent uniform **field** law of all
  110 raw T₁ products, in their actual positions. Draw the thirty
  original L₂ mask words once, independently of the products.
* For the rest of X₂ impose the packing and digit restrictions
  on the response and opening of level one, the range test on
  that response, and zero padding. Allow arbitrary values meeting
  these restrictions. Allow prescribed opening and image words
  in the two prices, including an image law of rank zero.
* Use the actual integer L₂ response, require admission, charge
  the bit ceilings, and count only histories missing **both**
  the direct and the primary price limits.

Let E require admission and average response energy
R̄ = ∑ⱼ Rⱼ/512 > 29175. There is a choice in this class for which

    Pr[E] > (384/125) 2⁻¹³⁶,
    on E,   U > T,    A(H) > 512 · 10⁹,    M ≥ 240.             (67)

Thus even with the full raw law and the two prices, discarding
coverage and charging every such miss to q₀ or any admissible
graph fails. In this model (33) and (45) together would require

    Pr[E and covered] > 2⁻¹³⁷.                                  (68)

Indeed on E and outside coverage the primary bill is one. If q₀
is below one the graph must pay at least 240 by the pointwise
floor in [(49)](band_fit.md). Integrate the resulting inequality
and use the stated allowances. This loss survives replacing all
moment bounds by exact event probabilities.

**Scope.** This is a lower bound on the cost of a proposed
comparison. The remaining rows were constructed, and the prices
use prescribed offsets. No common tape or earlier request
producing this law has been shown. In particular we do not impose
the opening identity, the image equations on repeated rows, the
earlier suffix equations or the distribution of the first two
responses in this comparison. Neither (67) nor (68) is a lower
bound on a stock failure probability. No probability has been
subtracted from the actual budget in (45) or (33).

## Layout and prices

Use [Stock.pack](../StockSource.lean) on a vector of 128 copies
of −8. This gives x with runs −8,−16,−8,0 of lengths 16,48,16,48.
Take X₂ in rows 0 through 14 at position t to be cₜx, with
cₜ = 7/8 for t mod 16 equal to 4 or 5 and 1 otherwise.
The first twelve rows are packed L₁ response digits. All three
digits at a letter are the same since the plane stride is 16
cells. They give −2184 or −1911, both admitted. The next
three rows are opening digits. Of every eight planes with stride
two cells, plane two is −7. This increases the lowest conceivable
representative by 256, enough to be inside the field interval.

Use zeros elsewhere except on [15808,29888), which contains the
eight planes of the uniform products in [Stock.foldParts](../StockFold.lean).
At each position there are 13 or 14 raw rows, respectively at
256 and 768 positions. Their sets are rows 16–29, 16–28 and
15–28 on [0,192), [192,448) and [448,1024). The six classes
obtained by also specifying cₜ have at least 24 positions each.

For the L₂ opening take zero. Choose fixed image digits
as follows, repeated on all eight planes. In a column with
four image cells use 5, increasing to 6 on 60 weight units
in every cell. With five use 4, increasing to 5 on 159 units
where the bit ceiling occurs and 164 otherwise. The choices
are constant within each aligned group of eight. These are
valid field words. In every column ceil(gⱼ/50) = 506 and the
image excess above 43/2 per unit is at least 2700 after summing
positive parts. The [integer checker](joint_drift.py) verifies
all 1168 tests on the complete graph, with maximum 497238878237.
For the direct sum the common slope 169186 per response energy
unit gives lower bound 499285226736 at R̄ = 29175. For the
primary use the simultaneous intercept construction of
[the earlier calculation](residual.md#simultaneous-lower-bound-for-all-primary-rates)
at slope 180000 with the 2700 offset. This gives 612601973136
even at the least of all rates. Both calculations minimize
over all necessary table indices including saturation.

The following counting fact applies to any response vector with
R̄ > 29151. Center at 29151 and let h be the largest centered
coordinate. Partners of this maximum, including itself, contribute
at most h each, while nonpartners contribute at most −h. A
positive total requires at least 257 partners. In the indicated
price test each omission costs at least 29054275721 at x = 1167.
There are at most 17, including the diagonal. Thus this one row
has at least 240 enabled hits. This proves the deterministic
claims in (67).

## Counting a shared drift

Let a be the response of the first fifteen masks to x, before
multiplication by cₜ. Restrict all fifteen supports to the
first 126 sites. Every such signed word costs exactly 2⁻¹²⁹.
First allow all arrays of zeros and signs with **465** occupied
entries in total, without restricting row counts. Group the
126 sites into seven consecutive blocks of 16 and one of 14.
Fix their signed totals to

    b = (11, 31, 38, 21, −10, −34, −36, −16).

On a block of length l with n = 15l entries, the polynomial
marking occupancy has coefficient C(n,k) C(k,(k+b)/2) at k
and zero for impossible indices. Let D be the degree 465
coefficient in the eightfold product. By the [row balancing
argument](../universal/obstruction.md#counting-the-core-masks)
at each fixed profile of site occupancies and signed sums
at least a fraction 22⁻¹⁴ of arrays have every row count 31.
For clarity, the equal vector maximizes the count by pairwise
balancing. Conditioning on other rows leaves a fair binomial
split on sites with one of the two rows occupied. Each row has
mean 31 and variance at most 31(1−31/126) by independence
across sites. With d = 49/50 the mean of d raised to the sum
of squared deviations on the first 14 rows is at least d^(24·14)
by Jensen and at most the largest atom times 13¹⁴ by summation.
Use 22d²⁴ > 13. The checker gives

    D 22⁻¹⁴ 2^(−129·15) > 2⁻¹²³.

All subsequent tests depend on these fifteen masks only through
a. They are constant on each such site profile. It therefore
suffices to average under the unbalanced array law and multiply
by the displayed lower bound once. There is no assumption that
balancing preserves a uniform law on profiles.

## A tilted range calculation

First use full uniform radix grids in the raw cells, independently
of the arrays and masks. Write the resulting coefficient at t,i as

    Y = cₜ aᵢ + X.

Fix the raw supports. At this rotation, write X in independent
uniform logical letters. Its coefficients have absolute values
0,1,2. The sum V of their squares is 62r minus the number
of taps falling on packing singletons, for r = 13 or 14 raw
rows, by orthogonality of the packing rows. Require V ≥ 660
at every rotation for all three sets. The failure probability
is below 10⁻⁵. The checker splits the colex prefix into complete
blocks by the maximum index recursively. Within a block with
k optional sites to choose among h, s of which are singletons,
the count with j singletons is C(s,j) C(h−s,k−j). Add forced
sites and convolve over rows. Use a union bound, retaining
the two uses of the fourteen-row estimate.

Let β = 5/4 and λ = log(β)/8. Conditional also on the signs,
tilt X by exp(±λX). If at least 280 coefficients have absolute
value one, take 280 of them. Otherwise at least 96 have
absolute value two, and take 96 of these. Write each centered
letter in independent signs of amplitudes 1/2,1,2,4. Conditional
on all but the selected largest bits the tilted ±X is a
translate of 8 or 16 times a binomial random variable, with
success odds β or β². Thus for any real t

    Pr[±X ≥ t] ≤ .24 exp(−λt) E exp(±λX).

Indeed in the tilted measure sum exp(−λ(±X−t)) on the
upper tail. The first factor is at most one and subsequent
ones decrease geometrically by the reciprocal odds. The
checker bounds the largest binomial atom divided by one
minus this ratio. The bits in this argument need independence
only in a **single coefficient**.

The centered digit contribution to the moment is at most
exp(21.25 V λ²/2) by the sign expansion. Average the remaining
phase from letter mean −1/2 over the original mask signs.
A packing row with squared length w′ has row sum squared
at most 2w′, giving at most exp(.5 V λ²/2). Therefore the
moment averaged over signs is bounded by 1.0085^V. The
same colex histograms give expectations below 410 and 650
for 13 and 14 rows, respectively. Drop the support restriction
only on this positive upper bound.

The other part of the calculation retains the law of a.
Let A be negacyclic multiplication by x/8 restricted to
126 inputs. Write s for the column sums of the array, so
a = 8As. At either sign compute

    T± = ∑ᵢ E β^(±aᵢ/8).

In a block the row of ±A has a constant final value v and
possibly a prefix of m sites with value v+e, e = ±1.
The final value contributes β^(vb). Given occupancy k let
p = (k+b)/2, q = k−p, z = n−k. Multiply the coefficient
in the block polynomial by

    [u^(15m)] (1+β^e u)^p (1+β^(−e) u)^q (1+u)^z / C(n,15m).

Indeed given the block counts this prefix is a uniform
subset. Extract degree 465 after multiplying all eight
modified polynomials and divide by D. The checker gets
the prefix coefficients by multiplying the logarithmic
derivative by the three linear factors and comparing
coefficients. It scales the variable by 20 for integers and
rounds each modified block coefficient up in units 2⁻³⁵.
Direct subset enumeration through seven entries checks
the recurrence.

At fixed array and raw masks let eₜ be the expected number
of failing coefficients of cell t under its ideal grid.
Use β^(cu) ≤ β^u + 1 for c in [0,1]. On the original support
submeasure with V ≥ 660 everywhere, the integral of ∑ₜ eₜ
is bounded by

    .24 (256·410 + 768·650)
      ((T₋+128) β^(−273) + (T₊+128) β^(−239)) < .32.

The two failures require Y ≤ −2185 or Y ≥ 1912. We will
use the weaker .33. No union bound over profiles or
resampling of the masks has occurred.

## Simultaneous digit price

Let ā = E a under the array law. Denote a weighted average over
t,i with weights wᵢ/(1024·224) by brackets ⟨ ⟩. Put

    dₜᵢ = cₜ āᵢ + 17/2,   fₜᵢ = dₜᵢ/256,   q = ⟨d²⟩,
    Z = (896/65536) ⟨d c (a−ā)⟩.

Then |f| ≤ 49/8, 19264 + 448q/65536 > 30270, E Z = 0
and E Z² < 286². To reproduce the second moment, in each
block condition on the occupancy k and use its signed total b.
For coefficients u on its n entries, the variance of the
linear form is

    (k−b²/n) ∑(u−mean u)²/(n−1).

This follows by permutation symmetry and fixed sum. Its
mean does not depend on k. Conditional on all occupancies
the blocks are independent. Obtain E k by multiplying each
coefficient of one block by its degree and extracting the
same total coefficient as for D. Here the form coefficients
in ⟨d c a⟩ are the entries of 8A transposed against the
averaged weights wᵢdₜᵢcₜ/224, repeated in all fifteen rows.

Take Z ≥ −420. Its probability is at least
420²/(420²+286²) by the one-sided variance inequality.
Also require the V test and ⟨d E_grid X⟩ ≥ 0. For fixed
supports the last test passes at least half the time by
simultaneously reversing all raw mask signs. Remove ∑ eₜ > 3/2
by Markov. The surviving probability exceeds

    .99999 · 420²/(2(420²+286²)) − .33/(3/2) > .12.

Fix these arrays and masks. Let l,m be the low and middle
balanced digits of Y and h = (Y−l−16m)/256. Use ordinary
integer division with balanced remainders throughout. At
least one raw coefficient is odd in **each row**. Otherwise
the taps would occupy only whole pairs of packing positions,
contrary to the odd support. Thus l is uniform. We bound the
nonconstant harmonics of m modulo the period 256 of Y.

The modulus of a grid letter characteristic at argument j is
|sin(16πj/256)/(16 sin(πj/256))|. At 1,2,4 it is at most
G^(j²), G = .99364, by the even cosine average and degree-four
Taylor upper bound in the checker. The positive first lobe
is decreasing by that cosine average. Beyond it, through
128, the modulus is at most 1/2 by the denominator. Thus
the output modulus is at most G^660 at frequency 1 and
G^(4·660) at frequencies 2 through 64. At 65 through 128
use just one absolute coefficient one in each raw row,
each contributing below .1. Counting conjugates the total
is bounded by

    B = 2G^660 + 126G^2640 + 127·10⁻¹³.

By Fourier inversion the errors of E m² and E m from 43/2
and −1/2 are at most (43/2)B and 4B, respectively, since
these are the period means of the absolute observables times B.

Use the sum of the three squares with h² clipped at 64.
On admission this is the actual score. On any draw |h| ≤ 57
by 29·31·16 + 136 < 57·256. The tangent 2fh−f² bounds the
clipped square from below up to a loss of 2(49/8)57 per
failed letter. Consequently the expected sum of clipped
energies divided by 512 on the ideal grid is at least

    19264 + 448q/65536 + Z − 327 − 2·2(49/8)57 (∑ eₜ)/512.

Here the two low and two middle grid means give 19264.
The raw mean term is nonnegative by the sign test. The
middle error costs 448(43/2 + 2(49/8)·16·4/256) B < 327.
The first factor two in the final loss bounds wᵢ.

## Conditioning without losing the event

Within each of the six classes eₜ is constant. Thus eₜ ≤ 1/16.
On the ideal grid, cells are independent given the masks.
The probability of admission is at least (15/16)²⁴ by the
chord for log(1−x) and ∑ eₜ ≤ 3/2. Conditioning on cell
successes lowers the mean by at most 43008 (∑ eₜ)/512 since
each cell has score in [0,43008].

For the field restriction take a packet of eight positions
aligned at a multiple of eight. It contains at most 14·128
independent raw words. Each excludes 99 grid values. Let
δ = 14·128·99/2³². Admission and no exclusions have joint
grid probability at least (15/16)²⁴ − 128δ > 1/5. Hence
admission alone has probability above 1/5 in the field model.
After admission each packet's exclusion probability is at most
δ (16/15)⁸. Conditioning on no exclusions costs at most
86016δ (16/15)⁸ in total mean. This uses independence
**between packets** preserved by the product tests. The
remaining independent packet average is R̄, of mean μ > 29380.

Each of 128 normalized packet scores lies in [0,86016].
For t = 1/1250 the centered exponential moment of R̄
is at most exp((86016t)²/1024) by the bounded-variable
inequality. Equivalently, bound the second derivative of
each log moment by one quarter the squared range under
every tilt and integrate twice. It follows that

    E 1250 exp((R̄−μ−11500)/1250−1) < 5.

The integrand bounds R̄−μ−11500 from above. When R̄ ≤ 29175,
R̄−μ ≤ −205. Taking expectations gives
205 ≤ 11705 Pr[R̄ > 29175] + 5, hence probability above 1/64.
Multiplying 2⁻¹²³, .12, 1/5 and 1/64 proves (67).

## Verification and next use

Run `python3 -I -B replay.py OUT --section band_pair` in the
original directory with an unused output path. The numerical
checks use integers and rationals. The [private Lean scope](JointDriftScope.lean.in)
checks the count from a maximum, the omitted-column price,
the tangent with clipping, the mean-to-tail implication given
the exponential estimate, and the implication (68) from the
two budgets and the event lower bound. The law, harmonic
estimates, block arithmetic and instantiation are written
proofs with the indicated external checks.

This eliminates the option of treating the earlier response
and opening as unrestricted shifts after granting the raw law.
It eliminates **no stock hypothesis** of (45). In particular
the large third digits of the constructed earlier response
must be compared with the [actual high plane estimate](../universal/anyhigh.md).
The next question is how much of the common drift can remain
under that estimate and the actual earlier randomness, without
a lower bound on residual image rank. Preserve (33), the
challenge filter and the downstream first-passing law.
