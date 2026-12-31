# Two orientations and the remaining joint event

At a reached X₃ draw **one** fresh L3 attempt. At each physical
site let R and B be its contributions from rows 0–5 and 6–11
respectively. Let I = [−528,495]. Define two probabilities on
this attempt at fixed X₃.

* G is the probability that every |R| ≤ 512 and every B ∈ I.
* D is the probability of the same conditions and both B+R and
  B−R having an entry outside I.

Take expectations under the actual law of reached X₃ with zero
on earlier stops. Uniformly in the request,

    E G ≥ .27401,
    exhaustion at L3 ≤ .726 + E D,
    reached L3 bill at cap 40 ≤ .726 + E D.

In particular E D ≤ .264 would suffice for the first .99 ceiling.
The missing quantity is the mass of simultaneous failures at
**distinct sites**, under the original joint law. Neither E D ≤ .264
nor the original L3 allocation follows. G alone is not a pass event.

## Proof of the first line

For R alone use [the response bound](e.md) with a slight change of
threshold. At a fixed tilt a in (0,1), a padded [Fourier upper
bound](../../l3/review.md#finite-tilted-fourier-bound) on the scalar
tail at threshold x also works at x+k after multiplication by aᵏ.
Indeed the pad is nonnegative, the argument of its periodic function
is translated by k, and the Fourier modulus proof drops the phase.
The only remaining dependence on the threshold is the leading aˣ
in [tail](../../l3/direct.py). Use the same padding separately for
the two original tilts a and b.

Let U,V bound the two upper tails at 496 and 529 at the same
column and tilts, averaging over rotations. By sign symmetry,

    Pr[|R| ≥ 513] ≤ 2 min(a¹⁷ U, b⁻¹⁶ V)
                  ≤ 2(U+V)/(a⁻¹⁷ + b¹⁶).

[interface.py](interface.py) checks the factor is below .961 at
all tilt pairs in the table construction. Take this uniform factor
before maximizing over coefficient magnitudes or interpolating in
energy. The original Cauchy zero below 496 remains zero. Taking
the suffix minimum preserves the comparison and the cap is inactive
up to 86016. Thus the response union costs at most .961 · .475858661
on a fresh L2 draw including its pass indicator. By [L2 admission](../../EarlyAdmission.lean)
the probability that R violates its bound conditional on a successful
L2 trial is below .46. The selected mask conditional on finding a
pass has precisely this conditional law by [first passing](../../OutputLaw.lean).
This statement holds at each fixed earlier history.

The [stock fold](../../StockFold.lean) at level two uses the L2
mask only for the response part. The other six rows are fixed
before that proposal table. At fixed X₃ the two halves of the
**fresh** L3 attempt are independent by [the mask law](../../StockSampler.lean).
It follows that the conditional lower bound .54 may multiply the
probability of the B event, preserving the actual L2 reach weight.
The reached probability of its complement within reach is at most
.4925614 by [the suffix mean](b.md). [early_exceptional](../../EarlyStock.lean) and
[price_exceptional](../../Exceptional.lean) bound the three stop
probabilities, giving

    E G ≥ .54 (1 − 3·2⁻¹⁴⁹ − .4925614) > .27401.

No independence between the earlier images or between physical
columns is used.

## From orientations to retries

Reversing the first six masks preserves the attempt law. On G
outside D, at least one orientation passes. Thus 2p₃ ≥ G−D.
On G two violations at one site cannot lie beyond the same endpoint
since their average B lies in I. Opposite violations differ by at
least 1025 but 2|R| ≤ 1024. This proves the distinct-site claim.

For 0 ≤ t ≤ min(1,2p), the 4096th power of 1−p is at most
1.00001−t. For p ≤ 1/2 use the chord of (1−p)¹⁷ between 0 and
1/2. Otherwise use 2⁻¹⁷. Also 1−40p ≤ 1−t. Apply this pointwise
to t = G−D using [bill_eq](../../RetainedBudget.lean) and integrate.
[Routes.lean](Routes.lean) checks the separation and this last
transfer given the G lower bound and the two-orientation inequality.
It does not verify the Fourier table or identify the fresh law.

## Checks and limits

Run `python -I -B interface.py` in this directory. It rebuilds
the [two actual outputs](../breadth/stock.md) and uses 256 fresh
pseudorandom tuples per output, seed 15491. Each tuple uses the
same taps across every site. Columns below give counts.

| Output | R clean | B clean | G | + passes | − passes | D | G and exactly one pass | G and both pass |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Trace | 256 | 256 | 256 | 237 | 232 | 2 | 39 | 215 |
| Dense | 253 | 256 | 253 | 219 | 230 | 4 | 51 | 198 |

These are experiments on fixed histories. [A relabeling example](d.md)
shows why one-column laws do not suffice. More importantly, [the
shared-sign construction](g.md) satisfies the separate price ceilings
even with legal rotations. Its local exhaustion exceeds .99938,
though its entire family costs less than 2·10⁻¹⁰ on the reached law.
At that fixed array, G ≥ (1−.961·.329705905)(1−.126574931) and
D ≥ G−.00000030. Thus the seven separate ceiling values and local
packing do not imply the required D bound. Further progress needs
information about the earlier distribution.

## Why the new low-digit tail is still insufficient

[The eight means](paired.md) on the trace range from 613917/28672
to 624440/28672. On the dense replay they range from 1333030/28672
to 1551374/28672. The dense history therefore belongs to the rare
event with threshold 38, yet [its admission exceeds .065](a.md).
The new tail estimate alone would spend probability mass on this
history unnecessarily.

Conversely, there is a locally packed example meeting every separate
price ceiling with all eight means at most 25.375 and L3 admission
below .00000015. Modify [the shared-sign construction](g.md) by
using the first 28 positions of the 48 available pairs in each low
cell of raw index below 512, and 29 in each other low cell. Use all
48 pairs in every middle and high cell. Keep B unchanged. By
[the addresses](../../columns.md), every physical column still has
28+29+4·48 = 249 active response entries. Each low cell costs
at most 29·196/224 = 25.375 in mean-square units. The checker
verifies the placement. All original local digit constraints hold.

The support-uniform proof in g uses only the count per column and
the 48-position window per cell up to its final product over columns.
The active locations now vary by column. At fixed masks write pⱼ
for the probability that column j passes over its independent array
bits. Apply the arithmetic-geometric mean inequality to the pⱼ⁵¹²,

    ∏ⱼ pⱼ ≤ (1/512) Σⱼ pⱼ⁵¹².

For each term the ninth-moment proof gives E pⱼ⁵¹² < 85/10⁹.
This proves the same existence claim, including the two shift bounds.
The two large high digits in cell 2 are unchanged, so [the small
reached-mass bound](g.md#honest-mass-of-this-family) also applies.
This is a limitation of using low-digit summaries to combine the
two halves. It does not show that any fixed request has high
exhaustion.
