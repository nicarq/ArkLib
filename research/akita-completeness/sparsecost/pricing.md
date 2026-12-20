# Energy, openings and the original tariff

Fix the [signed interval](README.md), query and experiment there.
Use [the earlier selection comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2)
on the unnormalized reached law. All nonnegative comparisons are on
their respective raw marginals, with unnecessary tests removed.

## Deterministic zero sets

For an interval starting at i, include the digit columns from i up
to $\min(i+27,2560)$, excluding the latter endpoint. By the
[packing rule](../moving/history.hpp) with the
[corrected root radix](../reference/README.md#correction-to-the-root-response),
the first 60 S1 rows can be nonzero only at
$$
       R=\{\lfloor(6j+d)/256\rfloor:
                 i\le j<\min(i+27,2560),\ 0\le d<6\}.
$$
These are one row or two consecutive rows. The interval has at
most 162 slots, so no S1 column contains more than one of these
entries. E0 occupies 60 through 64 and half of 65. The signed T0
labels give 44 slots per column. The last half of 109 can be
unrestricted. The [earlier high scalar comparison](../highcost/high.md)
can use 52 mask rows per column, comprising one early slot, six E0,
44 T0 and one suffix.

There are 32 E1 cells per row starting at 12,288. The 128 T1 cells per
row start at 15,808. Therefore the following S2 blocks vanish.

* Take 16 through 21, adding 22 if E0 vanishes. Remove any block touched
  by a T1 interval from R.
* Add 12 if R lies above 31. Add 13 if R lies below 32 and E0 vanishes.

Each such block has zero opening energy and 80 zero image cells. The
active high inputs at stride 512 include at most one earlier E1 and
one T1 from R, with respective row strides 16 and four. Use the exact
residue classes of the possible rows. Charge T1 row 109 at the full
cell cap, and use [the previous binary and suffix intervals](../earlierenergy/earlier.md#e1-and-the-suffix).
The E1 cells below row 65 take the unrestricted cap. The comparison
keeps the spectral and energy means of each dense E1 separately, with
the [signed labels](../repeatcost/response.md#using-signs-without-duplicating-a-word).
The [layout](sparse_layout.py) omits only the prescribed zeros. The
[forward check](controls.py) compares the resulting counts with the
actual addresses for all 119 possible R sets, with and without E0.

## The projected cells and openings

At fixed independent earlier coins, the T1 multipliers in rows below
65 are known before reading the setup. Each product on its own
marginal is zero or uniform since a short nonzero entry is a unit.
For 65 through 108 use a complete signed T0 label away from the
support of V. Each such row has a segment of at least 128 columns of
T0 slots. Deleting at most 27 leaves a segment of at least 51,
enough for a complete eleven-slot label. At fixed x from
[the source proof](sources.md), all the setup entries in this
segment are free. If x vanishes the loss is $q^{-2048}$.
Use [the joint projections](sources.md#the-late-products) for the
ten high inputs and for the low and middle estimates below.

For blocks 0–11 and 14 use the [signed-copy opening argument](../repeatcost/response.md#using-signs-without-duplicating-a-word).
For 16 through 22, either the entire block vanishes or one
of its complete T1 halves is from a live row determined by the given
coins. Apply the [affine-half comparison](../shifts/argument.md)
in the latter case. Blocks 23 through 29 see pure T0-fed rows,
including row 108 in block 29. Blocks 12 and 13 use the
[four-variable bound](opening.md) when active. A zero opening can
be omitted by increasing its contribution to zero before charging
the positive part. The known empty blocks instead keep the full
saving of 4,816.

Block 15 contains the E1 rows from 96 through 109. At Boolean position
zero, rows 96 through 106 see each of the eleven x slot types once.
Take each of 16 Boolean lanes and subtract the first of these eleven
rows within that lane. On the support of four rows of P, at most
eight logical coordinates, a target column has 176 distinct digits
from 128 words. Other columns use no such digit. This comparison uses
[the injective mixed-sign digit map](../repeatcost/response.md#using-signs-without-duplicating-a-word)
on the 128 words, keeping all their other digits fixed on the enlarged
grid. The differencing map has rank 160, so the preimage of the span
of the seven other columns has codimension at least 153. As in
[the short-normal argument](../jointcost/normals.md), the rank and
subsequent point cost before selection is at most
$$
    8\binom{128}{4}(5\cdot8^{10}/q)^{128}5^{-153}
          +12N(128,2)/q^4 .
$$
The selected cost is below 0.026 parts per billion. It fits the
former block-12 normal allowance, which is no longer needed.
The late determinant loss and the zero-x exception fit within
$2^{-39}$. Use the [existing $427\cdot10^{-12}$ allowance](../fullcost/README.md)
for openings and the direct guard and $5\cdot10^{-12}$ for the
[39 image comparisons](../signedcopies/tail29.md) and uniform zero
halves. The first 29 groups each cover ten images. The last ten
groups are singletons. Additional structural zeros may replace
an upper price by its grid mean or use zero positive deviation.

## Two sides with the same masks

Use the original variables X, Y, $X_H,Y_H$ from
[the two centered pairs](../fiveactive/moments.md#the-two-centered-pairs).
Here X denotes the centered ordinary low sum. Write $Y=Y_0+Y_1$
with one sum per channel. Keep the common opening O. For $r=2,4$,
$$
 (X+Y+O)^r\le\frac{(X+2Y_0+O)^r+(X+2Y_1+O)^r}{2}.
$$
The same inequality is available for $Y_H$ alone.
[Lean](SingleSide.lean) checks the two powers. Apply this comparison
after charging a nonnegative fourth power that dominates the passing
excess. In particular no signed order-three comparison by convexity
is used. For each summand, the entire low pair remains in X.

On one side form the degree-four polynomial for one channel in
[the carried Fourier calculation](../middlecost/middle.md#recombining-moments-and-prices)
with [the single-side phase](sources.md#the-single-side-phase).
At m nonconstant sites of total power r, multiply its coefficient by
$2^r r!$ to price $2Y_i$. Use the [signed deletions](../fiveactive/moments.md#signed-terms-on-the-entire-draw)
only in the signed upper estimate. A factor two outside the sum
does not change the signs or frequencies. Take the independent
reference low moments and the [common-phase error](../fiveactive/moments.md#replacing-low-powers-inside-moments).
This remains valid since the total absolute site weight in $2Y_i$
is 448, the original total. Denote the resulting signed upper
moments of $X+2Y_i$ by $S_r$ and the absolute envelopes by $F_r$.

For an event of reached mass p, extend by zero and take the minimum
over the original orders s, now including one, with $ms\le64$.
The multiplier is $((201/200)/p)^{1/s}$. This bounds the **event
mean** of each required envelope by Hölder. At $s=1$ just divide
the unnormalized bound by p. The low projection error keeps order
two. No conditional second norm of the middle envelope is needed
since the entire off-diagonal form is priced separately. The powers
remain valid up to $p=1$. Keep the cutoff $\min(p,1/8)$ in the high
energy bounds, which use the [logarithmic estimates](../jointcost/energy.md#subsets-of-reached-prefixes).

For the ordinary opening the fourth upper mean is
$$
 S_4+.004 F_4^{3/4}+6\cdot157353 S_2+
            4\cdot4300000 F_1+3\cdot157353^2 .
$$
Indeed $F_4$ bounds the averaged fourth power by expansion, and
thus $F_4^{3/4}$ bounds the third absolute moment.
Use [the padded cubic estimate](opening.md#using-the-sign-of-the-third-opening-moment)
for the weak columns and $S_4$ alone without an opening.
The [replay](replay.py) takes the fourth root before adding the
carry and edge terms.

## High center and fluctuations

Use the [actual carry](../carriedcost/README.md#high-center-and-fluctuations),
with the separate fourth roots of the signed middle and low-only
bounds on the high pair. For the full off-diagonal form subadditivity
of the spectral norm gives
$$
       R_{\rm all}\le\sum_{\rm other}R_i+
                         \sqrt{U_{\rm late}Z_{\rm late}}.
$$
The ten late cells are in blocks 24–28. The mean square of their
frequency sums is at most the mean times the maximum. Apply Cauchy
to the square root for its event average. The [whole-form fourth
bound](../fullcost/estimates.md#the-centered-quadratic) gives
$\eta\kappa R_{\rm all}$, with the original diagonal cost 11.
The high center stays $6405/32+\xi U_{\rm all}$. The sorted cap
51,000 covers either side by the
[existing deterministic bound](../fiveactive/moments.md#event-means-and-prices),
since the weight in the doubled middle is unchanged. An opening
with four padded terms of weight 56 still has absolute bound 9,520.
Keep the actual passing tariff shift cap 76,272.

## Pooled allowance and direct denominator

Use the [original allowance](../collective/README.md) $W_j$ and the
[increasing convex price](../directl3/images.md) before rounding. In a band with m cells
let k survive deterministic deletion, k>0 in every enumerated column.
For the actual whole cell prices p and energies e Jensen gives

    W_j ≤ (m/k) Σ_live [1+p(ceil(k e/m))].

Indeed bound the rounded floor-average price by one plus the unrounded
price at the average of the k scaled cells. Round upward after taking
the average of their prices. At k=m use the ordinary sum bound without
the added one. Apply the image quantile at density 201/200 to the
scaled individual prices in the sorted integral. The same multiplier m
as in [the image comparison](../signed/README.md) accounts for all k terms.

For the denominator use the integer ceiling of each weighted term on
the right, including its added unit. Sum over the live cells of each of
the 39 original groups and center each cell at its rounded-up grid mean.
On further structural zero groups the mean may replace the entire
group sum, which only increases the comparison. Let μ sum these centers.
At every even r through eight, sum the group r-norm upper bounds σ_r,
using density 201/200 and independence only within each original grid
group. Then (V−μ)_+ has r-norm at most σ_r on the retained submeasure,
by the triangle inequality. [sparse_allowance.py](sparse_allowance.py) rounds the absolute value
of each centered grid moment upward before the binomial expansion and
uses the worst μ and σ_r across all layouts. Direct exhaustion can use
the lesser of the old reciprocal bound and

    g / (S − α (μ + min_r σ_r p^(-1/r)))

at quantile p if the displayed denominator is positive. Also include
0.503 σ₂/p in the minimum inside that expression. Indeed a grid group
deviation Z has nonpositive mean, hence E Z₊ ≤ E |Z|/2. After multiplying
by the group density d=201/200 and applying Cauchy this costs at most
(√d / 2) times its density-adjusted second norm. Since √d / 2 < 0.503,
summing and applying Markov gives the extra candidate. This upper
list may be less than one. Pad the direct reciprocal by zero off the
retained measure. Keep the original direct guard exception, and retain
the original D reciprocal everywhere for the response calculation.

When the opening block is deterministically zero, its centered
contribution is −4816. Drop the opening moment calculation and use the
tariff at 1557−4816 throughout that column. This is implemented by the
same directed minimum over positive tariff jumps as in
[the tariff script](../jointcost/pair.py). Other absent openings are priced without that
shift.

## Reference with the original D

For this step use the unrounded scaled sum with the extra unit and
its exact grid mean μ. Compute σ by summing the square roots of the
within-group variance times 201/200, rounded up for each group.
The positive deviation d=(V−μ)_+ has second norm at most σ, by the
same argument. On x_D≤3/4 one has S−αV≥g/4. The chord and the
original D in [the conversion](../repairclass/README.md) give

    Pr[H3 at the prefix] ≤ (1−g/(4S))^4096 + γβ₀ V/(S−αV) + D.

For g₀=S−αμ, expand the reciprocal once to obtain

    V/(S−αV) ≤ μ/g₀ + S d/g₀² + 4α S d²/(g g₀²).

Take expectation on the retained measure, using E d ≤ 0.503 σ and
E d² ≤ σ² by the preceding comparisons. Add (0.2167/0.75)^24 for
the original multiplier tail and 6·10^(-12) covering the image
exception and retry. [sparse_allowance.py](sparse_allowance.py) performs this calculation. It does
not require any additional phase assumption.

## Integrating the two charges

Use the [sorted price comparison](../signed/credit.md) with the
[carried center](../carriedcost/README.md#combined-norm-and-original-prices).
The direct denominator depends on the deterministic set of zero
blocks through bounds which are maximized across the layouts before
sorting. The response denominator is the original one in all
layouts. At each column set $a=(\mathrm{norm}/\mathrm{budget})^4$. Multiply the direct reciprocal
by a, the response reciprocal by $(a-1)_+$. Integrate against the
upper cell quantile and multiply by $\gamma\beta_0 m_i/g$.
Use the common exceptional mass
$432\cdot10^{-12}+2^{-39}$ at cost one on the direct branch and at
$5\gamma S/g$ on the original charge. The direct calculation also
includes $2^{-490}$ for the residual retry power.
[replay.py](replay.py) reconstructs the decreasing lists from the
481 event masses, matches the two integrations at each final
ceiling and checks every placement against 0.004.
