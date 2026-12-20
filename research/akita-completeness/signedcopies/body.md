# Signed copies through the first 280 images

Fix an admitted nonzero short row $V$ and signs $s_i\in\{1,-1\}$ with
$M_{i,j}=s_i V_j$ for $0\le i<1024$. Keep the fixed ordinary query,
[honest ideal shared setup](../retained/argument.md#scope) and
[73,231 bytes](../refs/schedule-catalog.tsv#L94). Write $q=2^{32}-99$,
$F=\mathbb F_q$ and $R_n=F[X]/(X^n+1)$. The setup tape consists of uniform
$U_j\in R_{2048}$. Let $x=\sum_j V_j U_j$. Since a nonzero short $V_j$
is a unit, x is uniform and the first images are $s_i x$. No tail, column
activity or sign pattern assumption is made.

**Claim.** For the 28 blocks numbered 0–14 and 16–28, each block has a
joint comparison of its ten images with ten uniform elements of $R_{128}$,
allowing a structural zero block. The common exceptional mass through
first-passing selection at L1 is less than $2^{-63}$. These comparisons
cover 104 of the 124 positions left in [the joint estimate](../interiors/price.md).

Use the [comparison convention](../repairclass/comparison.md) on one proposal
at each earlier level. Nonnegative upper integrands may drop the indicators
of later stops, other good events and passage of other columns. Local response
digits are needed only where the response fits. All tests are on the raw
measure before selection. They do not guarantee a law conditional on every
reached transcript.

## Lists and signed digits

Follow the [corrected assembly](../reference/profiles.cpp#L63) and
[layout](../retained/argument.md#one-block-at-a-time). Row a of an output
block reads the 64 big setup entries $64a+k$, $0\le k<64$, each consisting
of 16 small entries. Once the local block source is fixed by sequential
affine observations, the remaining tape is uniform on an affine space.
Failure of joint rank gives an active physical row a. Restrict the dual
identity to its band or any subset of whole big entries there. The other nine
targets disappear. For each fixed nonzero functional on row a the
[packed list argument](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank)
gives the following bounds.

* With both small factors active, invert the multiplier and packing. Each
  tested scalar takes at most 16 values.
* With one factor active, every pullback is paired in each 128-entry cell,
  with coordinates $(v,\iota v)$, $\iota^2=-1$. After undoing the active
  multiplier and a fixed coordinate change, each tested scalar identifies
  two original digits, giving at most 256 values. The coordinate change
  is linear over F and applies to the projected component of any vector.

For a **fixed** observation space of dimension at most $2048+d$ obtained
by adding at most d scalar dimensions to the x measurement, the paired
intersection has dimension at most $1024+d$. Indeed x alone has the
simultaneous rotation symmetry in the cited proof. Equivalently, on any
one big address with $V_j\ne0$ the x pullbacks fill the whole big dual
and pairing there costs 1,024 dimensions. If none exists the restricted
x span is zero. With pivot counting and a union over possible functionals
the list size is bounded by
$$
 N(d)=\frac{q^{128}16^{2048+d}+2q^{64}256^{1024+d}}{q-1}.
$$

The denominator counts just one representative per line of nonzero
functionals over F. Rescaling a rank-failure identity, including all
its observation coefficients, by a common nonzero scalar keeps the
same source. This applies independently to each of two hypothetical hits.

Each raw word of x is centered. Let $d_e^+,d_e^-$ be its opposite balanced
radix-eight digits, $0\le e\le10$. There are carries with
$$
 d_e^++d_e^-=c_{e-1}-8c_e,\qquad
 c_{-1}=c_{10}=0,\qquad c_e\in\{0,1\}.
$$
Indeed balance $c_{e-1}-d_e^+$ in $[-4,3]$, then the next carry is
zero or one. The top carry vanishes since both encodings are exact.
Given one sign's digit and the incoming carry, the other digit and the
outgoing carry are determined, by symmetry also starting with the minus sign.

As in [the digit map](../law/prefix.hpp#L11), group the 2,048 words in
eight groups of 256. This gives 88 planes numbered $11g+e$, eight successive
planes in each of eleven big slots. Knowing one sign of a whole slot suffices
to compute both signs there given the carry into the first plane. At any
internal native-group boundary the carry resets to zero. Thus **ten vectors
of 256 bits** suffice for processing the eleven slots in any order. This
counts boundaries between big slots. Later, when using whole openings,
we separately use all $2048\cdot10$ individual carry bits.

## Blocks 6 through 9

For a response position j the low radix-16 plane appears at $k=3j-64b$.
Its 2,048 logical digits give the response modulo 16. In particular all
positions used below fit the integer response bound
$110\cdot31\cdot4<q/2$. Use the actual position formula even on blocks
starting in the middle of a triple. All rows before 109 are fixed given x
and the L0 coins. Row 109 contains the nonlinear part, starting at column 128.

Use the [ordinary L0 products](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block)
with the following smaller observations after x, chosen just to determine
the local source. H denotes the ordinary high part and R the reduced product.
B indices are zero-based among the eight B0 products. The initial consistency
is fixed from the input and coins.

| Block | S1 columns touched | Extra observations |
|---|---|---|
| 6 | 128–149 | A0 H and B 0–6 H |
| 7 | 149–170 | B 6–7 H, D0 H and B 0–7 R |
| 8 | 170–191 | All B and D0 reductions, then both binary chains |
| 9 | 192–213 | Same as block 8 |

The A0 high part has 2,047 possible scalar coordinates and each B or D0
high part has 255. A forced last zero is included in the actual assembly.
The B and D0 reductions have width 256. At blocks 8 and 9 the subsequent
ordinary chain products read only the first 32 setup entries. Their maps
can depend on the earlier observations. They vanish identically on the
restrictions used below.

### Larger ranks on blocks 6 and 7

For b equal to 6 or 7 let d be the rank of the listed extra observations on
the kernel of x. Their maps are fixed given x and coins. If $d\ge1493$, at
most $N(d)$ source patterns on the full band can cause a failure for a given
a. Before fixing the extra values, each possible tuple has mass $q^{-d}$.

On block 6 the source recovers the entire readout. The low planes cover
columns 128–149. Subtract the earlier response contributions and invert
the row-109 mask in $\mathbb Z[Y]/(Y^{128}+1)$ modulo 16 on each stride-16
lane. Its 31 signs give odd weight, hence a unit modulo $1+Y$ and then
modulo 16 by [ramification](../mixed/argument.md#reading-a-mask-from-low-bits).
This recovers the short row entries exactly. The complete A0 high digits
and all seven B high digit arrays fit through column 149.
Thus $N(d)q^{-d}<2^{-4000}$ per physical row.

For block 7 the same low-plane inversion covers columns 150–170. It
recovers the entire B 7 and D0 high parts. The [binary chain](../moving/history.hpp#L74)
concatenates all eight B reductions **before** its
[plane-first bit assignment](../law/prefix.hpp#L25). Its B bits begin
50,688 scalars after column 128, at column $152+3/4$, and span 32
columns. Therefore the low 18 bits of the canonical negative of every
one of the 2,048 reduced words are recovered. Use d scalar pivot
coordinates for the extra measurements on the x fiber. At most 255
pivots from B 6 H need their full field cost. Each other pivot has at
most $2^{14}$ possibilities since the negative canonical representative
is below $2^{32}$. This gives at most $2^{32\cdot255+14(d-255)}$
tuples per source.

The block-7 per-row bound for $d\ge1493$ is therefore
$$
  N(d)2^{32\cdot255+14(d-255)}q^{-d}<2^{-128}.
$$

### Smaller ranks and both later blocks

Use this case for $d\le1492$ in the two preceding blocks and always in
blocks 8 and 9. Select the following projection for the active a.

* In blocks 6 and 7 use the whole band.
* In blocks 8 and 9 with $a>0$, take three consecutive complete groups of
  eleven big addresses $11h+u$, $0\le u<11$, within the band.
* For these blocks with $a=0$ take $33\le k<64$, meeting just groups 3–5.

On this projection the observation map has scalar rank at most $2048+1492$,
and the cost beyond x is at most 1,492. For blocks 8 and 9, the chain maps
vanish. In group h and slot u, the multipliers in the eight B reductions
come from slot u of images $s_{128v+h}x$, $0\le v<8$. On every group, use
one common product by the negative digit arrays and one difference product
by the positive minus negative arrays. The negative product, summed over
all three groups, has the same coefficient in every band. Each group
difference has its own vector of zero and one coefficients. Thus at most
four reduced products and D0 remain, costing $5\cdot256=1280$. This is
just a dimension bound on the restricted maps. No signed row is replaced
in the experiment.

For any tested address $64a+k=11h+u$, its entire observation map is known
once slot u of x is known in both signs. In particular the maps of A0,
D0 and x themselves are fixed before x. Unknown A0 terms involving x have
already been included in the x span. This use of the actual local maps
will permit **adaptive** reconstruction of a short list.

Fix an S1 row r from 66 through 76 and vary only its L1 mask. At a low
plane in the projection, the digit slot of x used in that row is
$$
 v=(256r+j-16768)\bmod11=4u+t\pmod {11},
 \qquad t=256r-16768+4\cdot64(b-a)\pmod {11}.
$$
The actual sign there is known. Every projected residue u has such a low
plane, with just one possible exception. For block 8 and $a=0$ there are
ten, missing one residue in the full eleven. As r varies we may use any t.
The permutation $u\mapsto 4u+t$ has a fixed point and two cycles of length
five. If a low residue is missing, make it the fixed point. Seed one
position of each cycle, including the fixed point. If any projected address
has $V_{64a+k}\ne0$, include its residue as one of these three seeds.
A missing low residue needs no outgoing edge.

Take two hypothetical proposals for the mask of r with **different
supports**, holding the tape and the other masks common. Two low digit
readouts at a chosen k determine the signed slot v. Subtraction removes
the common offset. On every lane the mask difference is nonzero modulo
two, so divisibility by 16 of its product with an input difference forces
that difference to be divisible by eight, by the same ramification
argument. This identifies the input in $[-4,3]$. Thus after specifying
the three seed slots and the ten boundary carry vectors, a pair of hits
can be decoded by following the two cycles. At each edge both current
observation maps are known **before** reading the corresponding low
response digits from the lists.

Here is the count on this adaptive tree. Fix both output functionals and
their active factors. Use the same formal scalar coefficient vector on
the observation rows throughout each hit, with separate vectors for
the two hits. These vectors exist by the rank-failure identity. For a
one-factor functional, if a seed address has nonzero $V$, impose the
pairing constraint on that big address **first**. It is known then.
Its image on the x part alone has rank 1,024 modulo the paired subspace,
so it removes at least 1,024 dimensions from the eventual image of the
full coefficient-to-pullback map. If V vanishes everywhere on the
projection its x part costs zero in the first place.

At a node, query the recovered logical coordinates of the next low
plane, using the linear transformations for the fixed functionals.
Each is a linear form of its own coefficient vector, determined by the
history. A form constant on the current affine solution set has at most
one possible answer. Every branching query adds an independent equation
modulo the initial constraints and earlier queries. On **each completed
path** all queried forms factor through its final projected pullback map,
which has rank at most 3,540. Thus at most 3,540 forms can branch for a
two-factor hit and at most 2,516 for a one-factor hit. This reasoning
never grants a half dimension for arbitrary later adaptive equations.
Prune paths with no genuine completion. Giving each child of a node
equal weight shows that the number of leaves is at most the product of
the alphabet charges along a worst path, even with interleaved queries.
The completed pair determines x.

Consequently the mass of two hits with differing supports is at most
$$
 \frac{2^{3\cdot2048\cdot3+10\cdot256} N(1492)^2}{q^{2048}}
 <2^{-250}.
$$
Here the seed digits were counted in the positive orientation. This is
a count over the original uniform x, allowing every other tape entry
compatible with each such x. The offset from row 109 is allowed to depend
on x and on that other tape information.

At fixed tape and frozen masks, write p for a hit by a single raw mask at
the specified row. The [independent supports](../foldlaw/argument.md#why-the-low-digits-suffice)
are uniform among $2^{98}$ possibilities. Equal supports contribute at
most $2^{-98}p$ to two hits. Jensen or the second moment gives
$\mathbb E p\le2^{-98}+2^{-125}$ per row. This is a comparison on
one actual proposal, with no extra masks in the protocol.

### Cost of these four blocks alone

For any fixed V and signs as above the raw exceptional mass for all forty
images is at most
$$
          20\cdot2^{-128}+40(2^{-98}+2^{-125}).
$$
This is below $2^{-92}$ even after the [first-passing transfer](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2)
of $251/250$ through L1. The comparison is joint within each ten and uses
no additional rank, tail or support test.

## The other blocks

For b in 0–5, 10–11 the response avoids the nonlinear columns entirely.
Use the same two-mask argument on all low positions. Every low residue
occurs, so all eleven slots are recovered directly, without any seed or
carry bits if the positions share one input label. The check below selects
a complete eleven-slot label in a single S1 row on each such block.
Only x is observed and the fixed list $N(0)$ suffices. Its two-hit term
$N(0)^2/q^{2048}$ is below $2^{-250}$, giving the same
$2^{-98}+2^{-125}$ per output choice. For blocks 12–13 the source is
fixed before setup. Zero gives zero and any nonzero entry is a unit.

Block 14 contains the [partial openings](../moving/points.hpp#L87) of
S1 rows 64–95. Use just rows 66–76. For the independent E1 point let
$W_h$ be the multilinear weights on 256 positions and $A_i$ on sixteen
lanes, in $K=\mathbb F_{q^4}$. Let $D_{u,j}$ be the sum of the sixteen
coefficients of slot u of the positive digits at positions $16j+i$ weighted
by $A_i$, $0\le j<128$. Give all $2048\cdot10$ carry bits. After removing
the known correction from the minus digits the eleven openings at index j
are the matrix product of these sums with
$$
 C_{r,u}=\sum_{\substack{0\le h<256\\
               256r+h-16768=11n+u}}
              s_n W_h,\qquad 66\le r\le76.
$$
At the Boolean position selecting $h=0$ this is a signed permutation,
since $256$ is coprime to eleven. Its determinant has degree at most
88. The lane map is injective on $[-4,3]^{16}$ unless some nonzero
difference in $[-7,7]^{16}$ has weighted sum zero. For each such difference
evaluation at a Boolean lane proves a nonzero polynomial of degree at most
four. The total exceptional point mass is thus at most
$(88+4\cdot15^{16})/q^4$. On a good point the openings and carries
determine x. The source depends only on x and the coins. The x-only
list on each row costs at most $2^{20480}N(0)q^{-2048}<2^{-32000}$.

For blocks 16–22 use [the earlier comparisons](../exterior/argument.md#which-images-are-covered).
For 23–28 the entire space of T0 observations has scalar dimension 2,048,
hence every projection satisfies the [retained rank test](../retained/argument.md#row-test).
It works for all ten rows. Price each of the thirteen blocks by the weaker
$2^{-277}$, allowing the structural zeros as there.

Combining the preceding terms, after the same transfer through L1, gives
a loss below $2^{-63}$. This last total is controlled by the lane
injectivity estimate. All these comparisons use the original law.
[Block 15](point15.md) has a separate comparison for all ten images.
Block 29 and the response term still require their own estimates.

## Replay

Run `bash check.sh` here using Python 3.10 or later. [The primary
calculation](body.py) checks the suffix coverage, the two cycle lengths,
all 440 choices of block, physical row and forced seed residue, and the
integer estimates. [The control](body_control.py) assigns individual
coefficients in forward order, reconstructs the low edges without the
affine formula, searches all triples of seeds, checks digit negation,
tests an adaptive list in a small field and prices both active-factor
cases over the rank ranges. The probability and rank implications are
written proofs.
