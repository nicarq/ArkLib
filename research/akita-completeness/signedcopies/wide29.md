# The last block without a tail or sign-period requirement

Use the [fixed signed-copy experiment](body.md), arbitrary ordinary
query and unchanged plan. Every root digit row is $s_iV$, where $V$ is
nonzero and $s_i\in\{-1,1\}$. Work on a prospective L0 pass at fixed
setup-independent coins. Pay all losses on the raw measure before
transferring through first passing.

* Outputs 4 through 9 of block 29 admit individual whole comparisons
  for **every** such input.
* For outputs 0 through 3 the tests below suffice for the two individual
  half comparisons of
  [the half-price calculation](../partialrank/README.md#pricing-two-halves).
  No observation of B0, T1 or a later product enters the tests.
  The minor argument below also permits a certificate before setup.

The ten comparisons together add less than $2^{-90}$ after selection,
plus $251/250$ times the raw probability of an L0 pass and a failed
test. A test holding identically or certified by the minor argument
needs no residual term. Combine with [the first 280](body.md) and
[block 15](point15.md) on the same experiment. There is no new
sampling step and the 73,231 bytes are unchanged.

## Tape and tests

Let $x=VU$ and $Y=T_1[109]$. Use the
[ordinary products and affine order](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block)
and [last block layout](../lastviews/README.md). The two large fields
both have degree 1,024 over $F=\mathbb F_q$, $q=2^{32}-99$. Intervals
exclude the right endpoint. On the first 256 big columns form a matrix M
with one row for $V$ and rows 0 through 108 of $S_1$. All of M is known
given x, input and coins. For a column set S write $r_\pm(S)$ for its
ranks in the two fields. Put
$$
 A=[53,128)\cup[195,216)\cup[224,256),\qquad K=[153,180).
$$
For $0\le a<4$ use
$$
 H_a=64a+[4,12),\qquad
 C_a=[32,256)\setminus\big([216,224)\cup(64a+[0,53))\big).
$$
Test
$$
 d=\min_\pm\{27-r_\pm(A\cup K)+r_\pm(A)\},\qquad
 g_a=\sum_\pm\{r_\pm(C_a\cup H_a)-r_\pm(C_a)\}.
$$
The first is the minimum dimension of the projection to K of the
kernel of M on $A\cup K$. Subtract the dimension of the subspace
vanishing on K to see this. The second measures the cost of extending
variations on $H_a$ onto $C_a$ while preserving M. It suffices to
have $d\ge20$ and all $g_a=0$. There are weaker options.

Let u upper bound the rank over F of the eight vectors
$(1,s_{128v},s_{128v+1},\ldots,s_{128v+127})$, $0\le v<8$. One may
always take $u=8$. The ordinary B0 products together cost at most
$511u$ scalar dimensions on a fixed x fiber. At each slot of each
label their multipliers are a common average of the two sign digit
arrays plus the sign times a common half-difference. Thus dependencies
of these vectors are dependencies of the eight products. A sign
period dividing 128 allows $u=1$, and a sign period dividing 256
allows $u=2$.

In each row of this table, each listed pair is a sufficient lower
bound on d and upper bound on **each** of $g_1,g_2,g_3$. Use the
$g_0$ bound in the middle column.

| u | Maximum $g_0$ | Pairs $(d_{\min},g_{\max})$ |
|---:|---:|:---|
| 1 | 3 | (9,3), (12,4), (22,5) |
| 2 | 3 | (9,2), (11,3), (18,4) |
| 3 | 2 | (9,1), (11,2), (16,3) |
| 4 | 2 | (9,0), (10,1), (14,2), (23,3) |
| 5 | 1 | (10,0), (13,1), (19,2) |
| 6 | 1 | (13,0), (17,1) |
| 7 | 0 | (16,0), (23,1) |
| 8 | 0 | (20,0) |

For output 0 alone $d\ge9$ and its column suffice. The remaining
outputs can also use their tests separately.

## Six whole outputs without tests

Row 108 of $S_1$ contains a complete eleven-slot label of some signed
x. In either field its projection onto this label determines x since
a short slot is recovered from its projection by the
[short-pair argument](../retained/argument.md#scope). If the whole
row, extended by zeros, lies in the span of V in that field, there
are at most $q^{1024}$ such projections. The two-field loss on uniform
x is at most $2q^{-1024}$. Otherwise $T_1[108]$ is uniform given x,
before any other L0 observation.

For $4\le a<10$ vary only $64a+[0,4)$. These entries see the complete
eight-plane encoding of the last half of $T_1[108]$, and no T1,
binary-chain or L1 observations see the variations. In fixing the
whole block one can therefore charge just x and the L0 ordinary
products on this strip. It meets at most two groups of eleven
consecutive addresses. By the
[common-product count and ordinary half-rank bound](point15.md#a-restricted-paired-estimate)
the list uses $D=2048+2047+4\cdot511=6139$.
All restricted maps are fixed given x and coins. The mass of each
specified pattern is at most $q^{-1024}$ before fixing the other
observations, since it determines that half of the image. With P as
in the cited list, the six tests together cost at most
$2q^{-1024}+6P(D,0)q^{-1024}$.

## One translation of the eight reductions

Let $B_v\in R_{256}$ be the reductions of the eight B0 products.
On the kernel of x, their image contains every translation
$$
        (s_{128v} Z)_{v=0}^7,\qquad Z\in R_{256},
$$
except on an x event of mass less than $2^{-20470}$. Take the image
at fixed x, before any other affine observation.

Otherwise a linear functional on the eight reductions annihilates
that image but detects the stated translations. Restrict its pullback
to the 88 width-256 taps on the first eleven big setup entries. On
these taps the eight multipliers are the digit planes of $s_{128v}x$.
The functional there uses one sum $\alpha$ over positive signs and
one sum $\beta$ over negative signs. Their difference acts nontrivially
on some field of $R_{256}$ since the translations were detected.

Keep this field and the 80 taps of lower planes 0 through 9 in the
eight native groups. The projected pullback lies in a fixed space
of dimension at most 2,048, the corresponding restriction of the x
dual. Guess the field restrictions of $\alpha,\beta$ in at most
$q^{256}$ ways and the $2048\cdot10$ carry bits of
[the signed digit identity](body.md#lists-and-signed-digits). The
unknown positive digit planes now enter affinely by multiplication
against the nonzero functional $\alpha-\beta$ on that field. This
map from a projected digit plane to its dual pullback is invertible
since a nonzero field element multiplies onto the field. The projected
positive lower planes lie in an affine space of dimension at most
2,048. Each coordinate $a\pm\iota b$, $\iota^2=-1$, with both
digits in $[-4,3]$, has 64 possibilities and determines both digits.
Thus there are at most $64^{2048}$ lower-digit arrays for the guesses.

A prescribed lower array has uniform-x mass at most
$4^{2048}/q^{2048}<2\cdot8^{-20480}$. Indeed a word has at most four
lifts at ten digits. Including the two field choices gives the bound
$$
       4q^{256}\,2^{20480}64^{2048}8^{-20480}<2^{-20470}.
$$
On the good x set, partition the affine reduction law into cosets
of the displayed translations. Conditional on a coset, the 256 word
translations are independent uniform scalars. No independence between
the eight reductions is asserted.

## The fresh leading bit

Use the [actual chain order](../moving/history.hpp#L74) and
[plane-first encoding](../law/prefix.hpp#L25). The negative canonical
bits of the concatenated B0 reductions start at big column
$152+3/4$ of row 109. At $k=153+t\in K$ the entry contains bit t of
bands 2 through 7 followed by bit $t+1$ of bands 0 and 1, with the
common negative sign. On A the entries are fixed by x. The left part
uses only T0 digits and the right part is zero.

In either large field take any vector y on $A\cup K$, chosen given x
and coins, whose last nonzero K entry is k. Put $T=k-152$ and
$L=2^T$. For $h=S_1[109]y$ the probability that h
equals a prescribed function of x, the coset and the bits **below**
T in all eight bands is at most
$$
        \rho=\left(\frac{1+16\cdot2^{27}/q}{2}\right)^{256}
              <2^{-106}.
$$
This is an integrated bound for each such prediction rule. It need
not bound conditional probabilities at every lower-bit value.

For each of the 256 word indices use band 0 as reference. Attempt
the signed translation changing its canonical negative word by $+L$
when bit T is zero and by $-L$ otherwise. The other seven canonical
words change by the same amount times their relative signs. If any
would wrap modulo q, leave this index unpaired. The unmatched
probability is at most $16L/q$ by the two ends in each of eight
uniform words. Otherwise the move is an involution, keeps all lower
bits and flips bit T in every band. Partition the translations into
singleton or two-element orbits at each word. Conditional on these
orbits, the orientations of the matched pairs are independent fair
bits.

Changing orientation at index j changes h, up to an overall sign,
by $y_k X^j(X^{1536}\pm X^{1792})$. For any nonempty set of changed
orientations their sum is nonzero. Divide by $y_k X^{1536}$ and use
disjoint monomial ranges $[0,256)$ and $[256,512)$ in a field of
degree 1,024. Thus at most one choice of all orientations gives the
predicted value. Averaging $2^{-m}$ for m matched indices yields
the bound. Earlier evaluations with smaller last K indices may appear
in the prediction rule, since these use only lower bits.

## Cost of preserving the ordinary observations

Let N be the kernel of M on $A\cup K$, extended by zeros elsewhere.
Let W be the scalar row space on N of the extra A0 high part and all
ordinary B0 and D0 products. These maps are fixed given x and coins,
and
$$
           t=\dim W\le c=2047+(u+1)511 .
$$
The L0 binary products use only addresses below 32. Our directions
therefore preserve them when the ordinary observations are preserved.

In each large field choose d vectors in N with strictly increasing
last nonzero K index by elimination, before observing B. Write
$h_i=S_1[109]y_i$ for their evaluations in the chosen field.
The first evaluation is nonzero except at cost $\rho$. In particular
the map Y on N is onto before imposing W, by taking field multiples
of the first vector separately in the two fields. We next bound the
codimension $\ell$ of the image of Y on $N\cap\ker W$.

Split W by first projecting to $N_+^*$ and then using the kernel
of this projection on $N_-^*$. The dimensions $t_+,t_-$ sum to t.
The dimension of the intersection of W with the two-component
pullback of Y is at most the sum of the corresponding one-field
intersection dimensions, by the same projection and kernel. This
intersection dimension is $\ell$ since Y is onto on N.

For one field E restrict its W space successively to the first i
chosen E-lines. Let $e_i$ be the scalar dimension increment, so
$\sum e_i\le t_\pm$. Identify the dual of E with E by any fixed
nonzero scalar functional applied to the product. Let $k_i$ be the
scalar dimension of the possible $\lambda\in E$ satisfying
$$
   (\lambda h_1,\ldots,\lambda h_i)
                \ \in\ W_\pm|_{\text{first i lines}} .
$$
As $h_1\ne0$, $k_1\le e_1$. For $i>1$ there is at most one next
value of $h_i$ for which $2k_i>k_{i-1}+e_i$. In fact two such values
would give subspaces with intersection of dimension greater than
$e_i$ in the preceding solution space. Subtraction on this intersection
would give an equally large space in the new coordinate with all
previous coordinates zero, impossible by the definition of $e_i$.
The possible exceptional value depends only on x, coins and previous
evaluations. Apply the leading-bit bound and a union bound without
conditioning on these earlier evaluations. Summing the surviving
inequalities and using $k_i\ge k_d$ yields
$$
         d k_d\le k_1+\sum_{i=2}^d e_i\le t_\pm .
$$
Consequently except on mass at most $2d\rho$,
$$
               \ell\le \lfloor t/d\rfloor .
$$

Expose the remaining L0 ordinary and binary observations in
order, then $T_1[0],\ldots,T_1[108]$. The test just proved was
determined by x and B before these exposures. On each actual affine
fiber the directions in $N\cap\ker W$ give image rank at least
$2048-\ell$ for Y. Every prescribed Y therefore has probability
at most $q^{-(2048-\ell)}$ at this point. This requires
no independence of B after other observations.

## Four comparisons

Expose Y, then the actual ordinary A1, B1, D1 products and both L1
binary chains. The order is affine once preceding values are fixed.
As in [the block-29 suffix](../repeatcost/images.md#which-maps-are-known),
A1 only needs its high 2,047 coefficients. Subtract its term from
T1 in the T1 span. The remaining multiplier is fixed by $S_1$ and
coins. The five width-256 products cost at most $5\cdot511$.
Their multipliers can depend on Y only in $[216,224)$, by
[the band cuts](../law/prefix.hpp#L105). Neither $C_a$ nor $H_a$
meets those entries. No L1 response digit occurs in the last block,
so ring-valued products suffice on unsuccessful L1 draws too.

On $H_a$ the tested source consists exactly of the eight-plane encoding
of Y. The compensators in $C_a$ see zero target multiplier. Variation
on $H_a$ extends to preserve M on a subspace of scalar codimension
$1024g_a$, by the definition of $g_a$. For $a=1,2,3$ charge the full
2,048 for preserving Y. No binary map is touched. For $a=0$ the only
binary observations that see the strip are the whole first F0 and F1
ordinary products, each costing at most 255 scalars. F0 is known and
the F1 multipliers on the strip admit at most $2^{16384}$ guesses
for their eight big bit entries. All compensators miss both. Thus
these counts may be fixed **before** observing Y.

For $a=0$ use $A\cup K\subset C_0$. After preserving M, any variation
can further preserve Y by correction on N since Y on N is onto. This
leaves the whole kernel of Y in N for correcting the ordinary L0
observations. Their image there has dimension $t-\ell$ by rank-nullity
on the combined map of W and Y. Hence the cost on the strip of also
preserving these ordinary observations is at most $c-t+\ell$.
This is the same t as in the bound on the atom of Y.

All extensions here can use fixed linear right inverses once the
preceding maps are known. The admissible variation projected onto
$H_a$ has scalar codimension at most D in the following table.
Every restriction after the initial extensions costs at most the
number of scalar equations stated, even when equations depend on each
other. The unknown F1 bits account for b separately.

| Output a | D | b |
|:---|:---|---:|
| 0 | $1024g_0+c-t+\ell+5112$ | 16384 |
| 1–3 | $1024g_a+c+6650$ | 0 |

A failure of rank for either coefficient half of the output would
give a nonzero functional supported on that half, hence active in
both small factors by [halfDual](../partialrank/PartialRank.lean).
Its pullback on the eight entries lies in the annihilator of the
projected variations. Invert multiplication on the two factors and
undo packing. The resulting logical digits lie in the image of a
bilinear map of dimensions D and 128. The second dimension allows
an arbitrary inverse multiplier. The
[bilinear grid count](../foldlaw/argument.md#counting-a-bilinear-image-on-a-grid)
bounds the number of resulting arrays, including the zero pattern, by
$$
         1+\binom{D+126}{127}16^{D+127}.
$$
This counts both halves at once. Every array fixes Y. The list maps
are fixed on the fiber before Y given the guesses. Thus the total
failure probability for this output is at most
$$
             2^b\left(1+\binom{D+126}{127}16^{D+127}\right)
                         q^{-(2048-\ell)}.
$$

For output 0 replace one plus the nonzero-pattern bound by twice
the nonzero-pattern bound throughout. The worst resulting bound
over t occurs at zero. Increasing D by one multiplies the
nonzero-pattern part by at least 16 and for $\ell\le t/9$ the factor
$q^\ell$ is at most $16^{t-\ell}$. For outputs 1–3 use
$\ell\le\lfloor c/d\rfloor$. The table of tests gives less than
$2^{-96}$ for each output by the integer checks. Adding the
translation, bit and six-output costs and multiplying by $251/250$
gives the stated price.

## A sufficient test before x

This optional certificate avoids a residual probability over x.
Take P to be the rows of M through $S_1[64]$, including V.
Choose n rows among $S_1[65],\ldots,S_1[108]$ spanning these rows
for every x. Always taking all 44 works. With a sign period dividing
256, take row 65 and the eleven rows 66 through 76, since advancing
eleven rows advances 256 image labels.

Make an n-row matrix L. In the chosen row r, at column j let
$k=256r+j-16768$. Use $L_{rj}=s_{k/11}$ when $k\ge0$ and $11\mid k$,
and zero otherwise. For $S=A$ or any $C_a$ the rank of M on S is
at least the rank of the stacked matrix $(P,L)$ on S, apart from
the following loss. Apply the
[common perturbation](../repeatcost/images.md#the-repeated-templates)
of the first 256 uniform words of x, in each field. Partition by
intervals preserving all digits above the lowest of both signs.
Only slot zero varies, by the common degree-below-256 polynomial
times the indicated sign. Choose a minor with independent P rows
and extra L rows. The corresponding minor of M has leading coefficient
the nonzero minor selected, and degree at most n. Distinct choices
of the first 256 words give distinct field parameters. Across both
fields and all five sets the loss is at most
$$
     10n\left(\frac{2(\lceil q/8\rceil+2)}q\right)^{256}<2^{-502}.
$$

For a rank increment from S to $S\cup T$ use the upper bound
$$
        r(P_{S\cup T})+n-r((P,L)_S).
$$
This is computed separately in each field. It also works if the
P rows are replaced by any fixed larger row space containing them
on the 256 columns. Indeed enlarging the whole row space cannot
decrease the dimension of its subspace vanishing on S when restricted
to $S\cup T$. This gives deterministic sufficient tests using only
the row and coins, or only the row when a fixed enlargement works
for every choice of coins.

## Replay

Run the [local replay](check.sh) here. The main calculation
checks all the rank thresholds, placement and exact prices. The
independent controls rebuild the bit and slot positions, verify
the orbit argument at small moduli and test the scalar dimension
estimate separately.
