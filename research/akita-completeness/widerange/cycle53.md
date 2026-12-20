# Sign period 16 through support width 53

Use [the period-16 proof](period16.md) and allow a 53-column interval. For a start at or
above 256 the original p=0 proof in [the earlier comparison](../signedcopies/sixteen.md) works
unchanged. Its early rank bound is three, and 318 slots meet at
most three rows. The two candidate far shifts still cannot both
meet the interval.

For a start below 256 use the following modifications. Expose the
first two B1 bands before Y as in [the period-16 proof](period16.md). Early rows now end
at row 7 or sooner. Thus use A=[64,128) ∪ [195,216) ∪ [224,256)
and K=[153,184), leaving d=31−12−4=15 directions in each field
and ℓ≤136. Use P for all 22 residue sums. The fixed extra rows
are V and at most three early rows. All claims below are per field.
Keep the same H_a and C_a as in [the period-16 proof](period16.md).

## A crossing pair

On C_a consider column pairs c−176,c that occur there. These
differences vanish on P and every pure image row because the
translation advances 16 image labels. They cross 128, so the left
entry of row 65 is a fixed E0 entry while the right reads a signed
image slot. All eleven possible slots occur among the right entries.
This also holds for C₂ without 181 and for the smaller set
B=[16,128) ∪ [195,216) ∪ [224,256).

Thus row 65 adds rank on the compensators even with the four fixed
extra rows present. Indeed in the paired differences each choice
of varying slot gives a nonempty slope vector on a disjoint support.
Choose one outside the span of the at most four fixed vectors, then
use the degree-one minor argument in [the two-row proof](twoearly.md). Consequently row
65 incurs no rank gain when adding a target strip. This argument
only needs the original set for each of the four outputs and B.

## Gains through row 108

For a=0,1,3 pair each target position with its translate by +176,
+176,−176 respectively. These partners belong to C_a. Opposite
changes preserve P and the pure image rows. Thus for 1 and 3 the
gain is at most four. At zero only two early rows can touch the
pair positions. Indeed if three early rows occur then the first
starts at offset at least 196, since the second occupies 256 slots
and the third at least two of the 318. The largest partner is 187.
So the gain at zero is at most three.

For output 2 test the gain of H₂ on C₂ and separately that of
H₂∪J on B, J=[181,184). In both tests at most three dimensions
need be added for the four fixed rows. If three early rows occur,
the first is supported at offsets at least 196. It misses H₂ and
J. Either it also vanishes on the compensators or it has a nonzero
entry c there with partner c−176 there. The corresponding difference
detects that row while annihilating P and the pure rows. Thus this
first row adds no gain. Add the remaining three fixed rows and
use the preceding crossing-pair test for row 65 last.

It remains to bound the gain of the pure rows beyond P. Apply
the single-slot slope calculation of period16.md with only rows
66 through 76. Count n of those with varying signs inside some
residue mod 22 on the entire tested union. The other rows are
already in P. For a selected slot u count how many have opposite
signs on a pair of compensators with the same residue reading u.
The corresponding slopes are independent modulo P since these
rows use disjoint residues modulo eleven. Thus n minus that count
bounds the gain outside a one-plane minor loss of degree at most
eleven. The choice uses only the fixed signs. The test cycle53.py
checks all 32,768 orientations. The difference is at most one on
C₂, removing column 181 for orientations 2 and 21847. Restoring
that column cannot increase the gain. On B the difference is at
most three without a trim. Consequently the two gains including
all rows are at most four and six respectively.

## Final costs

Use [the period-16 proof](period16.md) for Y correction. In particular when the gain at
output 2 is four, adjoining J to B costs at most two, so there is
a free correction on B∪J. The other positive outputs still allow
all of K and all residues on A restricted to their compensators.
At zero the entire initial kernel is available. Therefore the
same scalar counts work, using ℓ≤floor(t/15). Charge 36 bit
predictions across two fields, and 2(5+2·11)=54 times the one-plane
loss for the five crossing tests and two pure tests in both fields.
The resulting selected loss for 0 through 3 is below 2^(-248) for
these near starts. Run python3 -B cycle53.py for the checks.
