# Extending width 43 to sign period 16

Use the same hypotheses as [twoearly.md](twoearly.md) except suppose the signs
repeat after 16 and V is supported inside a 43-column interval. Again
outputs 4 through 9 use the whole comparison of [wide29.md](../signedcopies/wide29.md) and
0 through 3 the two individual halves. The latter four use the
following extension of [signedcopies/sixteen.md](../signedcopies/sixteen.md).

If the interval starts at 256 or later the original period-16 proof
already works. The two candidate shifts by 704 and 880 cannot both
meet a 43-column interval. The only other use of the width there is
the early row count and the bound by two still holds. Hence use the
original losses in that case.

Otherwise the active early S1 rows lie between 0 and 6. Use the
opposite change at c+704 as in [twoearly.md](twoearly.md). B0 and D0 cancel as
704 is divisible by 176. V has no support at the extended addresses.
Band 1 of B1 is identically zero and band 0 uses only addresses
below 56. Expose both of these ordinary products before Y, once
T1 through row 108 has been exposed.

## A dimension and an atom bound

Work in each large CRT field. Enlarge the constraints through T1[108]
by the 22 residue sums P of [sixteen.md](../signedcopies/sixteen.md), which already cover the
full E0 rows, and preserve the 12 rows 65 through 76 exactly. They
contain the mixed row and span all pure X rows, since advancing eleven
rows advances 256 labels. Include V and the at most two early rows.
Thus there are at most 15 field equations beyond P. Use

    A=[56,128) ∪ [195,216) ∪ [224,256),    K=[153,184).

All 22 residues occur on A. Consequently the projection of this
kernel onto K has dimension at least 31−15=16 in each field.
Use d=16 lines in the ordered B0 bit prediction and the A0 high
dimension argument of [twoearly.md](twoearly.md), with these constraints. On the
good event the raw Y atom at fixed preceding observations has cost
at most q^(−2048+ℓ), with ℓ ≤ floor(t/16) ≤127 and t the scalar rank
of A0 high on that kernel. In particular the extra exposures before Y
did not touch the correcting directions.

## Corrections on the target strips

For each a=0,1,2,3 take the strip H_a as before and

    C_a=[16,256) minus [216,224) and 64a+[0,53).

Write g for the per-field rank gain of the enlarged constraints when
adding H_a to C_a. The existing p=0 check in [sixteen.md](../signedcopies/sixteen.md) gives
g≤3 for a=0 and g≤4 for the others. It allows three arbitrary extra
rows beyond P and the twelve templates, which are now V and the
two early rows. These rows need not satisfy a separate hypothesis
in that calculation. If the certificate for a=2 omits 181 the bound
persists on adding it back to the compensators because the rank gain
of a fixed strip only decreases.

For a=0 the above kernel on A∪K lies within the compensators, so
preserve Y at no extra cost and use the A0 saving t−ℓ. For a=1,3
the set A outside the respective forbidden band still covers every
residue modulo 22. The whole of K stays available. A single vector
on this restricted union preserving the enlarged equations and
nonzero on K therefore exists in each field. Choose it given x and
coins. The first-nonzero-bit argument in [twoearly.md](twoearly.md) proves its
Y evaluation nonzero outside the usual prediction loss. Thus Y
can be corrected for free in that field, before charging A0.

For a=2, whenever g≤3 charge an additional one-field dimension for
Y. When g=4 we prove it can be corrected without this charge. Put

    C=[16,128) ∪ [195,216) ∪ [224,256),    J=[181,184).

The gain from C to C∪J∪H₂ is at most six, as proved below. The
gain of H₂ over C∪J is at least its gain g=4 over the superset C₂.
Hence adding J to C costs at most two, so a kernel direction exists
on C∪J, nonzero on J. Its Y evaluation uses only x on C and the
three B0 bit entries on J. Apply the same first-nonzero-bit argument,
choosing the vector before B. The decision to use this case depends
only on x and coins. This gives a cost of at most four field dimensions
for the constraints through Y, separately in each field.

## Three additional positions in output 2

Here S=C∪J∪H₂. The indicators P have equal rank on C and S. As in
the p=0 argument of [sixteen.md](../signedcopies/sixteen.md), omit any pure row whose signs on
S are constant within each residue modulo 22, since its slot and sign
are constant there. Let n count the remaining pure rows plus row 65.
Use a single perturbation of slot zero. Each of these pure rows has
a different residue modulo eleven on which its slope is nonzero.
Whenever a pair of columns in C is congruent modulo 22, reads slot
zero and has opposite signs in a row, this gives a nonzero projection
of that slope modulo P. The nonzero projected pure slopes are
independent by their disjoint residues.

[check16.py](check16.py) enumerates the 32,768 orientations up to reversing all
signs. Subtract the number of these pure witnesses from n. The
remainder is at most three except in 32 orientations where it is
four. In those cases row 65 contributes one more independent slope.
Only row 76 has the same slot-zero residue. On columns j in this
residue let k=(j−128)/11. The two slopes in order (76,65) are

    (s_(k+256), 1_(k≥0) s_k).

A difference across 128 with the same residue modulo 22 always
detects the second coordinate. If row 76 has nonzero projected
slope, the program checks a nonzero two-by-two determinant of two
differences. The differences are at most two in magnitude so this
works in either field. In all cases at least n−3 independent slopes
survive. The one-plane minor argument of [sixteen.md](../signedcopies/sixteen.md) transfers this
to the true rank on C with degree at most twelve. Thus P and the
twelve templates together gain at most three dimensions. The three
arbitrary extra rows give the claimed bound of six.

## Counts

For a=0 use D≤13303−t+ℓ with b=8192 as in [twoearly.md](twoearly.md). For
a>0 use four field dimensions in each factor, the ordinary A0 and
A1 high costs, four remaining width-256 ordinary measurements after
dropping the zero B1 band, and the first F0 product on [16,32).
Thus D≤4·2048+2047+4602+255−511=14585, with no bit guesses.

[check16.py](check16.py) checks the additional rank tests and selected bound.
The prediction count allows 32 evaluations for the original ordered
lines and six for the three positive outputs. The perturbation loss
uses 120 times the worst 256-word piece probability, covering the
original eight output/field tests and the two new ones at degree
at most twelve. The added selected loss on outputs 0 through 3
when the interval starts below 256 is below 2^(-248).
