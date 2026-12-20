# Block 29 with periodic or localized digit rows

Use [the fixed signed-copy experiment](body.md). Require the signs
$s_i$ to have a period $R\in\{1,2,4,8\}$ and V to be nonzero. Either
of the following conditions on the 2,560 **digit columns** suffices.

* The support of V lies in an interval of at most 27 consecutive columns.
  The entries in the interval can be arbitrary short root digits.
* The entries satisfy $V_{c+P}=V_c$ wherever both indices exist,
  for a positive integer P in the following table.

| R | Upper bound on P |
|---:|---:|
| 1 or 2 | 21 |
| 4 | 20 |
| 8 | 13 |

In particular a period of five in the digit columns works for all four
sign periods. A single active column works at every location. There is
no tail assumption and no lower bound on the first 60 response ranks.
Keep the ordinary query arbitrary.

**Claim.** Each of the ten physical images in block 29 has a comparison
with one uniform element of $R_{128}$. The ten comparisons together cost
less than $2^{-59}$ after selection through L1. They need no joint law
of the ten images. Combined with [the first 280](body.md) and
[block 15](point15.md), this supplies the 29 groups of ten and ten
singletons for all 300 images, allowing the earlier structural zeros,
with total selected loss below $4\cdot10^{-12}$.

## The first compression reduction

Use the [actual L0 assembly](../reference/profiles.cpp#L63),
[plane-first bit map](../law/prefix.hpp#L25) and
[chain](../moving/history.hpp#L74). All eight B0 products are identical,
since the signs repeat after 128. Call their common reduction B in
$R_{256}$. Before fixing any other L0 product, B conditional on x is
uniform except on an x event of mass below $2^{-20000}$.

Indeed a failure of surjectivity on the kernel of x gives a nonzero
functional w on $R_{256}$ whose pullback lies in the x span. Its
multiplication pullback as a linear map of one multiplier plane has
scalar rank $r=128$ or $256$, and there are at most $2q^r$ choices
of that rank by the two CRT factors. Restrict to group zero, namely
big addresses 0 through 10. Its taps are the digit planes of $s_0 x$.
Use just the 80 lower planes. The pullback from these digit variables
has rank $80r$ and is required to land in a **fixed** space of dimension
at most 2,048, the restricted x span. Pivoting on the lower digit grid
gives a probability at most
$$
             4\sum_{r=128,256} q^r 8^{2048-80r}.
$$
Here and below the two-point sum includes only the two stated ranks.
The factor two beyond the count of w uses
$(2^{32}/q)^{2048}<2$, since at most four centered field words have
a given prefix of ten radix-eight digits. This argument is on the
original uniform x. On its good set use the uniform conditional B law
only before imposing any other observations.

## Uniformity of the last T1 product

After x expose the ordinary L0 products and both binary chains in
[the affine order](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block),
fixing $S_1$. Next expose $T_1[0],\ldots,T_1[108]$. We prove that
$T_1[109]$ is uniform on the remaining fiber, outside a small earlier
exception. The exceptional test uses just x, B, input and coins.

Set $m=11R$ and use the following disjoint address sets within the
first 256 big entries.
$$
       A=[32,128)\cup[195,256),\qquad K=[153,184).
$$
On all these addresses the ordinary B0 and D0 multipliers repeat
with period m. Indeed a shift by m advances a B0 label by R and an
opening label in D0 by $8R$. The ordinary root partials E0 have the
same signs as the input by linearity, although their digit arrays need
not negate. On every full row 60–64 of opening digits and 66–108 of
image digits the S1 multipliers also repeat with period m in the
column. For the image rows the shift advances exactly R labels.
The binary L0 products only use entries below 32. On A the multipliers
in row 109 are known given x, since the right interval is zero and
the left interval consists of image digits. Row 65 is also known
given x, but has a cut at 128 between opening and image digits.

### Directions before seeing B

In each big CRT field separately we construct a vector y supported on
$A\cup K$, nonzero on K, preserving all L0 measurements and the first
109 T1 products. It will depend only on x, the input and coins. The
actual variations can use arbitrary scalar multiples in that field.
To preserve ordinary products, impose exact zero sums of the varying
**big entries** within the indicated classes. A zero sum in one CRT
field with the other field held fixed has zero change as a big
polynomial, coefficient by coefficient.

For the periodic case put $n=6P$. The early S1 multipliers have period
n in the column by the six consecutive response slots per root column.
The multipliers for x and the ordinary response product in A0 have
period P. Require zero sums at each residue modulo n and at each
residue modulo m. These conditions preserve all the stated products
except possibly $T_1[65]$. For a set of column indices S let $r(S)$
be the rank of its incidence columns with a one in each of its two
residue classes, keeping the two vertex sets separate. This rank in
every field is the number of vertices minus the number of connected
components, counting isolated vertices. Negate one part to get the
oriented incidence matrix. A forest gives independent columns by leaf
removal, and each remaining edge is a sum along the forest path.

The dimension of the projection of the zero-sum kernel onto K is
$$
          31-r(A\cup K)+r(A).
$$
This counts the kernel before and after setting the K entries to zero.
The minima for $R=1,2,4,8$ over the stated P ranges are 26, 26, 31
and 25 respectively. One more field equation to preserve $T_1[65]$
leaves nonzero projection to K. All incidence choices work over both
fields.

For interval support, pair $k\in K$ with $k-88\in A$, giving the
opposite change there. Use just the k for which both V entries vanish.
At least four k remain since the interval has length at most 27 and
can meet at most one of the two intervals. These directions preserve
x and A0, and since $m\mid88$ they cancel B0, D0 and the full periodic
rows of opening and image digits. The early response slots of all
active columns span at most $6\cdot27=162$ consecutive positions of
the flattened array, hence meet at most two early rows. At most two
field equations for them and one for row 65 again leave a vector
nonzero on K.

### A bit plane forces a nonzero last multiplier

The B0 bits begin at $152+3/4$ big entries in the last S1 row. For
$0\le t\le31$, let $p_t$ be the polynomial of degree below 256
whose coefficients are bit t of the canonical representatives of
the 256 words of $-B$. In particular, a single bit plane spans all
eight identical reductions in order. For $k=153+t$ in K the entry is
$$
 -\left(1+X^{256}+\cdots+X^{1280}\right)p_t
 -\left(X^{1536}+X^{1792}\right)p_{t+1}.
$$
The first term uses bands 2 through 7 and the second bands 0 and 1 of
the following plane. This formula needs no other chain data.

In each field let $153+t$ be the first nonzero coordinate of y on K.
The equality $S_1[109]y=0$ in that field fixes $p_t$ given all other
bit planes and x. Indeed $X^{256}$ has order 16, so the six-term
geometric sum is nonzero, and a degree-below-256 polynomial embeds
injectively in a degree-1,024 field. All earlier K coefficients of y
vanish. On A the multipliers need no B data. For fixed x on the
surjectivity set, count all other 31 planes against the uniform
$R_{256}$ denominator. The two-field exception is at most
$$
                   2(2^{31}/q)^{256}.
$$
This avoids assuming uniformity of a bit given the other bits.
Consequently multiplication by the two indicated directions supplies
both components of $T_1[109]$ freely on the honest affine fiber. This
is before any second-level product observation involving its value.

## Comparing one physical output

Now fix $T_1[109]$ and the ordinary A1, B1 and D1 measurements, followed
by the two binary chains in actual order. The maps are affine given the
previous values. A1 needs only 2,047 high words. Its term from the T1
products is in the T1 span. After subtracting that term, use just the
ordinary product with the level-one response, which is fixed by S1 and
the coins. The other five products have 511 coordinates each. Even
when dropping the L1 passage indicator we can use its full ring
response here. Block 29 uses no response digits from L1. These data
fix its source, with all padding kept as scheduled.

Fix $a\in[0,10)$ and restrict the rank-failure identity for this single
image to
$$
             H_a=64a+[4,12).
$$
In the [block-29 layout](../lastviews/README.md#one-observation-order-per-position)
these eight big addresses multiply exactly the eight-plane digitization
of all of $T_1[109]$. Thus any fixed source pattern there has mass
$q^{-2048}$ given the preceding fiber. We will construct lists **before**
this last value is fixed, despite the additional measurements on the
final fiber.

The fourth B1 ordinary map uses this last T1 value only on $[216,224)$
by [the band cuts](../law/prefix.hpp#L105). The other ordinary
multipliers are already known. No addresses below 4 will be used.
The H chains and all width-64 chain products thus disappear. If the
first F0 product is needed its map is known from B, costing at most
255 scalar dimensions. The first F1 product is the only adaptive map
left. On each of the big entries it meets within $[4,16)$ allow
$2^{2048}$ possibilities for its bits, and add at most 255 scalar
dimensions for that one ordinary map. This union is fixed before
observing the last T1 product.

For the next counts, D bounds the scalar dimension of a list observation
map on $H_a$, and b counts enumerated bits. Apply
[the paired estimate](point15.md#a-restricted-paired-estimate) with
$e_0=0$. Every extension of a variation below is by scalar copies or
linear combinations of whole big entries, so the shift identities
still hold. The price for an output is at most
$$
                2^b P(D,0)q^{-2048}.
$$
The letter P in this formula is the list function from the paired
estimate, unrelated to the horizontal period.

### Outputs 4 through 9

Use only $H_a$. No address below 256 changes. The list span needs just
x, A0, B0 and D0. The eight B0 products are identical. Thus
$D=2048+2047+2\cdot511=5117$ and $b=0$.

### Outputs 0 through 3 with interval support

Use opposite changes at $p+88$ for $a=0,1$ and $p-88$ for $a=2,3$,
for every $p\in H_a$. These correcting positions miss the full target
band, fall in $[32,216)$ and cancel B0, D0 and every full periodic row
of opening and T0 digits. Pay $2048+2047$ for x and A0. No V absence
is needed on these entries.

At most one early response row meets the varying columns. In increasing
order the columns lie in two length-eight intervals whose starts are
88 apart. The first and last possible offsets differ by 95. To hit
these offsets in distinct early rows would require a response interval
of length at least $256-95+1=162$. At equality its first slot must
be the last offset, which is odd in each case, while all six-slot
groups start at even positions. Thus the one early product costs at
most 2,048 dimensions. For $a=0$ both sets of entries are below 128,
so rows 65 and 109 also cancel by periodicity within their left
parts. For $a=1,2,3$ allow two more whole products.

Putting this together gives the following upper bounds.

| a | D | b |
|---|---:|---:|
| 0 | $4095+2048+2047+5\cdot511+2\cdot255=11255$ | 16384 |
| 1–3 | $4095+3\cdot2048+2047+5\cdot511=14841$ | 0 |

### Outputs 0 through 3 with a periodic digit row

Use the same two residue systems as in the first graph. For $l=16$
or 4 set
$$
 C_l=[l,256)\setminus([216,224)\cup(64a+[0,53))),\qquad
 g_l=r(C_l\cup H_a)-r(C_l).
$$
The used source has no entries beyond offset 52, so the compensators
give zero target contribution. For $a=0$ always $g_{16}=0$. For
$a=1,2,3$ either $g_{16}\le2$ or $g_4=0$. This is the second incidence
check. Use 16 whenever possible.

Extend variations by a fixed scalar linear map on $C_l$ canceling
their two residue sums whenever possible. Explicitly, project the
vector of sums onto the span of the incidence columns of $C_l$ and
apply a fixed right inverse with negative sign. The remaining sums
are measured by $g_l$ big scalar combinations of the eight input
entries, one per quotient dimension. Requiring these combinations
to vanish suffices for full cancellation. Include them as
$2048g_l$ scalar observations in the rank test. On their kernel the
L0 ordinary measurements and all T1 products except possibly rows
65 and 109 have zero change. This is a restriction of the rank test,
not a claim that every input direction has exact compensation.

Pay for the remaining two whole T1 products, A1 and its five ordinary
companions, and the indicated binary measurements. The numerical
bounds are

| Case | D | b |
|---|---:|---:|
| $a=0$ | $4096+2047+5\cdot511+2\cdot255=9208$ | 16384 |
| $a>0,\ g_{16}\le2$ | $4\cdot2048+2047+5\cdot511+255=13049$ | 0 |
| $a>0,\ g_4=0$ with 4 used | $4096+2047+5\cdot511+2\cdot255=9208$ | 24576 |

In particular [the ordinary columns on the extra entries](../moving/history.hpp#L175)
can use the 12 big F1 bit entries at offsets 4 through 15 in the last
case, with full enumeration of the unknown multipliers.

## Transfer

On the good affine leaves the individual image is uniform, by the
linear rank test and uniformity of the tape on the fiber. For all
listed $(D,b)$ the count $2^bP(D,0)q^{-2048}$ is less than $2^{-63}$.
Together with the reduction cost the selected exceptional mass is below
$$
        \frac{251}{250}
        \left(2^{-20000}+2(2^{31}/q)^{256}+10\cdot2^{-63}\right)
         <2^{-59}.
$$
Only the analytical observations differ among positions. There is no
new sampling step, no alteration to the shared tape and no change in
the 73,231 bytes of the plan.

## Joint L3 cost

For this class of signed copies the [joint price](../repairclass/README.md#the-same-300-outputs)
therefore gives
$$
             \Pr[H_3]\le0.003704842+\mathbb E[1_{R_2}D].
$$
The only change in that calculation is the selected loss for the 39
image groups. In units of $10^{-15}$, [the original calculation](../repairclass/reserve.log)
rounds the fee up to 3,704,841,825,849 and the remaining terms to 33.
Even adding the full 4,000 for our comparisons leaves the rounded
bound unchanged. This pays for all the images. The [original
response charge](../residualrank/response.md) still has to fit
within 295,158 parts per billion for the 0.004 diagnostic.

## Replay

Run `bash check.sh` here with Python 3.10 or later.
[The primary checks](tail29.py) use connected components for the two
residue tests, scan every interval of 27 columns and verify the slot
geometry and rational prices. [The second program](tail29_control.py)
uses independent sparse elimination on the incidence columns,
enumerates response phases, rebuilds the native digit and bit
streams, checks the periods across the opening and image cut and
recomputes the price ceilings. The conditional rank and probability
implications are written proofs.
