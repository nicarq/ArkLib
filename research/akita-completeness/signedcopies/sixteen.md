# Sign periods dividing 16

Use the [fixed signed copies](body.md) and arbitrary ordinary query.
Suppose the signs repeat after 16 rows. Either of these conditions
on the common nonzero row of 2,560 digit columns suffices.

* It has horizontal period $P\le20$ or $P\in\{32,64,128\}$.
  Period P means $V_{j+P}=V_j$ wherever both indices exist.
* Its support is contained in at most 27 consecutive columns, all
  numbered 256 or higher.

Then the six whole comparisons and the four two-half comparisons
in [the last-block calculation](wide29.md) hold without a residual test
term. Here the six whole outputs are numbered 4 through 9. The selected
loss on the ten outputs is below $2^{-90}$. The
[half prices](../partialrank/README.md#pricing-two-halves) keep the
original honest experiment and the same 73,231 bytes. The discrete
checks below concern **all** orientations of the stated signs.

## Preserving the first observations

For every change on the first 256 big addresses we can extend it
linearly beyond address 639 to preserve x and the ordinary A0, B0 and
D0 measurements. A shift by 176 big entries advances an image label
in B0 by 16 and an opening label in D0 by 128. Thus for the periodic
case give address $j+704$ the opposite change to j. For each of j
and $j+704$, apply an opposite change to an entry in $[1408,2560)$
in the same residue modulo P, adding changes at coincident addresses.
This preserves x and the ordinary response product of A0 since V and
the response repeat after P. For the interval case use just one
opposite change at either $j+704$ or $j+880$ outside the interval.
Both options are on the B0 and D0 taps, and the interval cannot meet
both. Neither the initial nor the compensating position sees V.

Write L for the 60 early rows of $S_1$. Use one of the following
fixed bounds.

* For a period dividing a member p of
  $\{10,11,12,13,14,15,17,18,19,20\}$,
  L is in the span of the residue indicators modulo $6p$, by the
  six-slot response encoding.
* For a period dividing 128, L has rank at most three. Three row
  lengths give 768 slots, a multiple of $6P$. For interval support
  the early rows have rank at most two, since 162 consecutive
  response slots meet at most two rows. Use the bound three in
  either case and label it $p=0$.

The second line works whenever L has rank at most three in each
field and the stated linear extension of the initial ordinary
observations is available. The argument needs no other input property
beyond the fixed signed-copy hypotheses and period of the signs.

The full opening rows 60 through 64 have period 22 in the column,
since this advances 16 opening labels. Enlarge their span to all
residue indicators modulo 22. Include the $6p$ indicators for
positive p. Call the resulting fixed matrix P, using just the
22 indicators when $p=0$. In formulas below the letter P denotes
this matrix. Use the 12 additional rows 65 through 76 for the mixed
boundary and all pure image rows, since an advance by eleven rows
shifts the image labels by 256.

## Observing the final image

Use $A,K,H_a$ of [the last-block proof](wide29.md#tape-and-tests).
For $p<20$ the rank gain of P from A to $A\cup K$ is zero except
at $p=17,18,19$, where it is 1, 8 and 14 respectively. This is the
incidence calculation in the controls. With the 12 additional rows,
and at most three early rows when $p=0$, the gain remains below
$|K|=27$. Thus in each field there is a vector supported on
$A\cup K$, chosen from x and coins, nonzero on K and preserving
all T1 observations through row 108. Extend it as above. Neither it
nor its extensions following multiplication by any field element
touches the binary L0 products.

By [the signed translation](wide29.md#one-translation-of-the-eight-reductions)
and [the bit evaluation](wide29.md#the-fresh-leading-bit), except
on raw mass at most $2^{-20470}+2\cdot2^{-106}$ the two vectors
give nonzero evaluations in their respective fields against row 109.
This test uses x and the B0 reductions before the other observations.
The two evaluations give the full big output by taking field multiples.
Consequently $Y=T_1[109]$ is uniform on the actual affine fiber after
all L0 observations and the preceding 109 T1 products. The same
directions will be available to preserve Y for output zero.

### A shared correction for outputs zero and one at period 20

For $p=20$ replace A by $A'=A\setminus[64,117)$ and use
$K'=[153,184)$. The positions of $A'$ cover all 22 residues.
The early rows have at most 15 phases since
$120/\gcd(256,120)=15$. After the residue constraints and the
15 early and 12 other rows, the kernel projection onto $K'$
therefore has dimension at least $31-15-12=4$ per field.
Both address sets are available for outputs zero and one.

Here the B0 reductions are identical because the signs repeat after
128. Apply [the common reduction argument](tail29.md#the-first-compression-reduction),
which uses only this equality and group zero. The first nonzero
coordinate on $K'$ fixes one plane in the event of a vanishing
evaluation. The [same geometric sum](tail29.md#a-bit-plane-forces-a-nonzero-last-multiplier)
works up to the final pair of planes. Thus
$2^{-20000}+2(2^{31}/q)^{256}<2^{-200}$ covers both fields together.
This proves uniformity of Y for the purpose of pricing every output
and permits its preservation within the compensators for both
outputs zero and one.

## Rank increments on a strip

For $a=0,1,2,3$ take
$$
 C=[16,256)\setminus\big([216,224)\cup(64a+[0,53))\big).
$$
For $a=2$ we also allow removing column 181. The choice is made
from the fixed signatures. Use $S=C\cup H_a$. In each field let
$g$ be the rank increment from C to S of rows 0 through 108 of
$S_1$. We show
$$
          g\le3\quad(a=0),\qquad g\le4+1_{(p,a)=(20,1)}\quad(a=1,2,3)
$$
apart from mass below $2^{-500}$. We have already provided for x
by extension at higher addresses.

The rank of P is the same on C and S in all the listed geometries.
We may enlarge the observed row space by P since the rank increment
counts the dimension of the subspace on S vanishing on C. When
$p=0$ add at most three to the final increment for L. Take n to be
the following upper bound for the remaining 12 rows modulo P on S.

* For $p>0$ use $n=12$, or $n=1$ if the signs repeat after two.
  In the latter case all eleven pure rows are 22-periodic.
* For $p=0$ include row 65 and count only the pure rows with differing
  signs on some pair of positions in S congruent modulo 22. All
  other pure rows are in the span of P on S because their slot
  numbers and signs are constant on each such residue.

For $0\le u<11$ make a matrix $L_u$ on rows 65 through 76. At
column j in row r set $k=256r+j-16768$. Put
$$
 (L_u)_{rj}=
 \begin{cases}
 s_i& k=11i+u,\ i\ge0,\\
 0&\text{otherwise}.
 \end{cases}
$$
Write $b_u=r((P,L_u)_C)-r(P_C)$. The finite check finds a slot u
and a choice of C such that
$$
 n-b_u+3\,1_{p=0}\le
 \begin{cases}
 3&a=0,\\
 4+1_{(p,a)=(20,1)}&a>0.
 \end{cases}
$$
In particular the choice is independent of x and the opening and
mask coins.

To transfer the rank to the actual rows, in slot u select a plane
$11f+e\in[8u,8u+8)$ with $e\le3$. Such a plane exists in each slot.
Vary the 256 words of native group f. For each word fix the lower
e balanced digits. The remaining quotient ranges over an interval
of consecutive integers. For the other sign the lower digits are
fixed too and its quotient is a constant minus the first quotient.
Partition each interval further so that all digits above e for
both signs are constant. Per raw word, over all lower residues, at
most
$$
       M_e=2\cdot8^e\big(\lceil q/8^{e+1}\rceil+2\big)
$$
pieces suffice, since the upper digits for each sign change only
at a boundary once every eight quotient values.

On a product of pieces, just the selected plane varies, by the
common polynomial of quotient changes times the sign. In the big
slot this polynomial receives the common shift
$X^{256(11f+e-8u)}$. Its distinct values stay distinct in either
field by the degree bound and invertibility of the shift. A minor
on C with independent P rows and $b_u$ extra slope rows now gives
a nonzero polynomial minor of the actual stacked matrix. Its leading
coefficient in the shifted field parameter is the selected minor,
and its degree is at most twelve. This is the
[one-plane argument](../repeatcost/images.md#the-repeated-templates)
with a choice among all eleven slots. The raw probability of any
failure for the two fields and four choices of a is at most
$$
                96\max_{0\le e\le3}(M_e/q)^{256}<2^{-500}.
$$
Since the stacked rank on S is bounded by the rank of P plus n
before adding the three possible rows, this proves the required
increments. No union over the input sign patterns is made.

## Counting and transfer

Proceed as in [the four comparisons](wide29.md#four-comparisons).
A variation on $H_a$ extends to C preserving T1 through row 108 at
scalar cost at most $2048g$, using the maximum bound on g in the
two fields. The extensions at high addresses are automatic.
For $a=0$ the corresponding sets for testing Y are inside C, so preserve Y for free there.
For $(p,a)=(20,1)$
use $A'\cup K'$ to preserve Y at no additional cost. This allows
one extra unit of g in that case. For all other positive outputs
charge 2,048 coordinates for Y. Allow the known first F0
ordinary observation on addresses 16 through 31, costing 255. The
only possible unknown L1 binary multipliers are the eight big F1
bit entries on $H_0$, as before. Together with A1, B1 and D1 this
gives

| Output | Scalar cost D | Guessed bits b |
|:---|---:|---:|
| 0 | $3\cdot2048+5112=11256$ | 16384 |
| 1–3 | $4\cdot2048+6650+255=15097$ | 0 |

For each half independently the functional has at most $q^{64}$
choices and is active on both small factors. Invert the multiplier
and undo packing, then pivot directly on the logical digits. A fixed
functional and guess gives at most $16^D$ arrays. Each fixes Y. The
price $q^{64}16^D2^bq^{-2048}$ is below $2^{-2000}$ in both cases.
Together with the six whole comparisons, the translation and bit
charges and the rank loss, the selected price is below $2^{-90}$.

## Finite check

Run the [replay](check.sh) with C++17 and Python 3.10 or
later. The [main enumeration](sixteen.cpp) takes all 32,768
orientations up to simultaneous sign reversal. Reversing every sign
negates the slope matrices and preserves the n test. The program
uses the two residue classes as the ends of each incidence edge,
adding a redundant constant for $p=0$. Its forest attaches a vector
of twelve slope coordinates to each edge. When the ends are already
connected, subtracting the corresponding path gives a vector on
a fundamental cycle. These cycles form a basis of the kernel of P
since a forest is independent and each cycle uses its own new edge.
Thus the rank of the vectors on cycles is precisely $b_u$. Gaussian
elimination over the actual prime field stops at the required lower
bound. The [log](sixteen.log) gives p, a and the counts for first
successful slots 0 through 10, then the count needing column 181
removed. The latter occurs just twice, when $p=0$, $a=2$.

The [independent controls](sixteen_control.py) assemble the array by
placing all labels forward. They check direct matrix ranks at 2,244
combinations, including both exceptional orientations, verify the
incidence increments and the high and low address counts, and check
the numerical prices by integer inequalities.
