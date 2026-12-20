# A cyclic rank bound for the last four images

Use the [honest shared setup](../signedcopies/body.md) and repeat one nonzero admitted row V at all 1,024 positions. Suppose its 2,560 digit columns have period $p\in\{24,28,32,36,40\}$, truncated at 2,560. The query is arbitrary and fixed before the experiment. These are the five longer periods of the [separate early pair estimate](../fiveactive/sources.md). The comparison here needs no lane rank or opening condition.

For periods 24, 28 and 32 all **300** outputs admit whole comparisons. For periods 36 and 40 we obtain **299** whole comparisons and two separate coefficient-half comparisons for output zero of block 29. Total selected loss is below $4\cdot10^{-12}$. The first 29 blocks use their usual groups of ten, including structural zeros. Each output of block 29 uses its own comparison. The [73,231-byte plan](../refs/schedule-catalog.tsv#L94) is unchanged.

The main calculation uses the fact that every early response row is a shift of the same string. Piecewise repetition creates a different constraint at the middle of row 65. A second application of the cyclic identity handles that cut.

## Fixing the early observations

Write $q=2^{32}-99$, $F=\mathbb F_q$, $x=VU$ and $Y=T_1[109]$. Work over the two degree-1,024 fields of [the big ring](../retained/argument.md#scope). All intervals exclude their right endpoints. Fix the input and the earlier independent coins on a prospective L0 pass. Keep the [affine order](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block), with x first.

A change of an entry $U_j$ for $0\le j<256$ can be extended without changing x or any L0 ordinary product. Put the opposite change at $j+704$. These entries have equal residue modulo eleven and lie below 1,408. This cancels the ordinary B0 and D0 products since their multipliers repeat after eleven. For each of the two changes, put its opposite at a position of the same residue modulo p in $[1408,1408+p)$. Summing changes at shared positions is allowed. These corrections miss the ordinary B0 and D0 products. The total changes by residue modulo p vanish, preserving x and the ordinary A0 response product. Indeed the L0 response before digitization repeats after p. Every added entry is past all 640 image addresses, the T1 products and the binary chains. The original change at j still needs to account for any binary observations at j.

In a large field set
$$
       n=6p,\qquad g=\gcd(n,256),\qquad m=n/g.
$$
The [first 60 rows](../fiveactive/sources.md#two-early-rows-and-ten-late-rows) are restrictions of the consecutive 256-step shifts of one n-periodic string of response digits. Write E for the span of all its g-step shifts, restricted as needed. Its dimension is at most $m\le27$. Write B for the eleven-periodic space. All full rows 60–64 and 66–108 belong to B. Row 65, denoted by L, has separate eleven-periodic pieces before and after column 128. Its left piece is fixed by the input and points. The right uses x.

## Leaving Y free

Use
$$
 A=[53,128)\cup[195,216)\cup[224,256),\qquad K=[153,184).
$$
On $A\cup K$ the projection to K of the kernel of $E+B+\langle L\rangle$ has dimension at least $31-m-1$. Indeed A alone represents every residue modulo eleven, so imposing the eleven sums puts no restriction on the K coordinates. At most m equations and one more for L remain. This leaves at least three dimensions in both fields. A nonzero projected direction may be chosen given x and coins. Its extension above misses both binary chains.

Apply [the common B0 reduction and bit argument](../signedcopies/tail29.md#the-first-compression-reduction) to these directions. On A, row 109 uses only x or is zero. On K the first nonzero coordinate of the direction makes one whole 256-bit plane of the common reduction uniquely determined by the other planes if the evaluation vanishes. The reduction is tested at fixed x before further observations. The joint cost of the reduction and both field tests is at most
$$
              2^{-20000}+2(2^{31}/q)^{256}<2^{-200}.
$$
After the ordinary L0 products, both binary chains and $T_1[0],\ldots,T_1[108]$ are fixed, Y is uniform on the retained affine fibers. This follows by extending field multiples of the two chosen directions. In particular the directions still work inside the compensating columns of output zero below.

## Columns for the four tests

For each $0\le a<4$ set
$$
 H_a=64a+[4,12),\qquad
 C_a=[16,256)\setminus\big([216,224)\cup(64a+[0,53))\big).
$$
The eight big entries in H read exactly the encoding of Y. The source vanishes on C by [the block layout](../lastviews/README.md#one-observation-order-per-position). Both sets avoid the fourth B1 terms depending on Y.

For a row space W define
$$
   r(W,C,H)=\dim W|_{C\cup H}-\dim W|_C .
$$
This equals the dimension on H of the rows in W vanishing on C. Adding a single row increases it by at most one. An extension from C to a larger set containing H can be counted by summing successive increments. Only the original C entries are ever used as compensators.

The [two calculations](orbit.log) give the following upper bounds on $r(E+B,C_a,H_a)$ in **each** large field.

| p | Output 0 | Output 1 | Output 2 | Output 3 |
|---:|---:|---:|---:|---:|
| 24 | 0 | 1 | 1 | 1 |
| 28 | 0 | 1 | 2 | 1 |
| 32 | 0 | 1 | 1 | 1 |
| 36 | 3 | 2 | 2 | 2 |
| 40 | 3 | 1 | 1 | 1 |

### The skew identity

Write a row of E at column $gt+i$ as
$$
 f_i(t)=\sum_{u\in\mathbb Z/m}a(u)s_i(t+u),
$$
with s the common response string divided into g residue classes. For two such rows f and h and each $d\in\mathbb Z/m$,
$$
       \sum_t\big(f_i(t)h_j(d-t)-h_i(t)f_j(d-t)\big)=0.
$$
In the term with shift indices u and v, change t to $t+u-v$ after exchanging the two shifts. [AkitaOrbit.skew_zero](Orbit.lean) proves this for a finite additive commutative group and a commutative coefficient ring.

Write each tested row as f minus an eleven-periodic row. For a pair of tested rows place their values side by side. Use n two-component variables for the early rows and eleven for the periodic rows. A zero requirement at c identifies variable $c\bmod n$ with periodic variable $c\bmod11$. After these identifications take formal determinants of pairs of variables, using antisymmetry and zero diagonal. The displayed equations are linear in these determinants. Use all $0\le i<j<g$ and all d.

For two new columns ask if the determinant of their two differences lies in the span of these equations. Each difference is the early variable minus its periodic variable. If all such determinants are in the span, every pair of restricted rows has all its minors zero. The increment on those columns is at most one by [AkitaOrbit.proportional](Orbit.lean). A zero increment in the table uses equality of the two variables on each tested column. The elimination uses only prime-field scalars, so every inclusion persists in both large fields.

For a bound of one use H directly. For a bound of two first add $64a+[0,8)$ to C, then $64a+[8,12)$. For a bound of three first add $[53-g,53)$, then $[53-2g,53-g)$, then H. Each step uses the enlarged zero set for the next calculation. [The control](control.py) uses step 256 to index each orbit and reverses the elimination order. It detects the failure of direct single-step certificates at $(28,2)$ and $(40,0)$.

### The cut at 128

For each increment bound of two or three we also need L to add no increment. Enlarge the periodic part to two independent eleven-periodic pieces. Use the same determinant calculation with 22 periodic variables and the original zero set C. Test the eleven differences of right and left periodic variables in matching residues. The ranks of their 55 determinant forms **modulo the skew equations** are

| $(p,a)$ | (28,2) | (36,0) | (36,1) | (36,2) | (36,3) | (40,0) |
|---|---:|---:|---:|---:|---:|---:|
| Rank | 45 | 48 | 14 | 45 | 3 | 27 |

Each rank is less than 55. Hence at least one nontrivial relation holds among the determinants of all attainable jumps. The jumps cannot fill the eleven-dimensional space. Otherwise choosing two coordinate vectors for the jumps would recover any coefficient of the relation. A jump is attainable precisely when its right-hand step, zero on the left, belongs to $(E+B)|_C$. Indeed one can move the left periodic piece into B. There is therefore a right-hand residue indicator outside that span, chosen before x.

As [the image digit stream](../reference/profiles.cpp#L47) starts at offset 128 in L, native group $0\le b<8$ and plane $0\le d<4$ affect residue
$$
            128+\lfloor(11b+d)/8\rfloor\bmod11 .
$$
These choices cover all eleven residues. Choose a pair for the missing indicator. Vary the corresponding 256 words of x, keeping all their other digits fixed. Per word there are at most $8^d(\lceil q/8^{d+1}\rceil+2)$ choices of the fixed digits. On each piece the change to L is the selected indicator times a monomial times a polynomial of degree below 256. Its field projection distinguishes all the changes. Thus at most one setting on the piece puts $L|_C$ in $(E+B)|_C$. The mass per field and test is below $2^{-735}$ on uniform x. This estimate precedes all further conditioning. Off the exception the extra rank on C from L is one, so adding L does not raise the increment.

## From increments to prices

For $a>0$ charge row 109 as one more row in each field. Where the table gives one, allow one more for L too. For $a=0$ with $p=36,40$ the directions on $A\cup K\subset C_0$ give row 109 full rank on the kernel of all preceding rows in C. It adds no increment. Hence the sum of the two field increments for the whole T1 row space is at most six in all these cases.

Use the [projected list estimate](../signed/tail.md#counting-lists-at-two-widths) on H and C. The L0 extension preserves x and the ordinary observations. Once Y is exposed, fix the A1 high and the five other ordinary products, then the binary products in order. As in [the earlier comparison](../signedcopies/tail29.md#comparing-one-physical-output), the T1 term of A1 is already observed. Its remaining multiplier and the other ordinary multipliers on H and C are known before Y. On outputs 1–3 the only binary cost is the first F0 product on the lower part of C. This gives
$$
       k=2047+5\cdot511+255=4857 .
$$
The projected whole T1 space has scalar dimension at most 6,144 and is invariant under simultaneous big rotation. Additional scalar constraints grow it by at most k. Count nonzero output functionals up to scale. The list loss for one whole output is at most
$$
      \frac{q^{128}16^{6144+k}+2q^{64}256^{3072+k}}
           {(q-1)q^{2048}} < 2^{-86}.
$$
In particular the list uses only the rotation of the whole T1 space. It takes the full scalar charge on the paired part.

For output zero also include F1 at 255 scalars and enumerate the 16,384 unknown F1 bits on H. The two coefficient halves each have only [both-active functionals](../partialrank/PartialRank.lean). For periods 36 and 40 the combined bound is
$$
      \frac{2^{16384}\,2(q^{64}-1)16^{6144+k+255}}
           {(q-1)q^{2048}} < 2^{-2110}.
$$
For periods 24, 28 and 32 the zero in the table follows already from the n and eleven residue identifications. Thus the [scalar incidence extension](../signedcopies/tail29.md#outputs-0-through-3-with-a-periodic-digit-row) works, paying both L and row 109 as whole products. Its $D=9208$, $b=16384$ give whole-output loss below $2^{-8255}$.

On the retained sets the uniform comparison follows from surjectivity on each affine fiber. The [six remaining outputs](../signedcopies/wide29.md#six-whole-outputs-without-tests) contribute below $2^{-90}$ before selection. Include the exceptional reduction and bit tests, at most eight cut tests and the four list prices. Multiplying by $251/250$ gives a total below $2^{-83}$ for block 29. Combining with [the 280 images](../signedcopies/body.md) and [block 15](../signedcopies/point15.md) gives the stated loss. Only a price allowing the indicated halves may be used with the two longer periods.

## Replay

Run `bash check.sh` with Python 3.10 or later and Lean 4.36.0 with Mathlib. [The main calculation](orbit.py) and [independent replay](control.py) verify the finite ranks, placement and integer prices. [The Lean audit](axioms.log) covers the five algebra declarations. The schedule, affine conditioning and probability argument above are written proofs.
