# Opening frequencies with a unit lane in the span

Fix an admitted input and ordinary query in the experiment of
[the main result](README.md). Use $F=\mathbb F_q$, $q=2^{32}-99$,
$K=\mathbb F_{q^4}$ and the 64-coordinate negacyclic ring
$S=F[Y]/(Y^{64}+1)$. The same fresh E1 point supplies all raw
partials, and the same fresh L2 point supplies all final openings.
Every probability here is on the raw law before selections.

## Why one frequency suffices

Use the [complete affine matrix](../excess/argument.md#charges-before-the-point)
of opening block 12 or 13. Its rows apply the four maps $e_tP$,
$t=0,1,2,3$, to differences of logical cells, with P the
[128-word packing](../law/prefix.hpp#L32). A frequency v in F on
physical coordinates is in its kernel precisely when each map
gives a scalar constant $C_t$ after application of v across all
cells. Within a tuple, sum the frequencies of identical positions
before applying this definition.

Use the [partial layout and Boolean selectors](../twoextension/opening.md#constant-columns-need-no-zero-slot).
All 32 cells of any early row b in the block are present. Write
$W_b\in K^{128}$ for its raw partial as a polynomial of degree at
most twelve in the common E1 point. Linear recombination of the
eight digits and four basis arrays implies
$$
           v e_t P W_b = C_t\,(1+16+\cdots+16^7)\sum_{j=0}^3 e_j.
$$
At a Boolean specialization the left side is in F, since every
entry of $W_b$ is an actual base-field word at a common position
and lane. For $C_t\ne0$ the right side is outside F. It follows
that if any left side at any Boolean choice is nonzero, the kernel
event for this **fixed** v costs at most $12q/q^4$. Choose one
witness before the E1 point, then sum over the q possible values
of its constant. This argument works at arbitrary frequencies
in F. It does not lift them to small integer normals.

For each fixed observation after the L0 mask draw, a kernel hit
therefore requires the following structural test, apart from this
per-frequency error. All four maps under v vanish on every
Boolean reading of the early rows. Each full early row visits all
$6p\le256$ slots, so all six radix-eight digits of every response
lane are tested separately. Recombine them in F. With R the raw
mask sum, the two adjacent logical entries in the reading at a
position and lane are now the corresponding entries of
$(U R,V R)$, where $(U,V)$ is the fixed digit-lane pair at that
position and lane. This step uses the actual L0 pass. After it
we may drop the pass and work with the unrestricted raw R on
these necessary events.

Take any F-linear combination of the recombined tests, allowing
different digit columns and lanes. By the input condition we can
use either $(W R,0)$ or $(0,W R)$ for a unit $W\in S$. The same
four maps and v apply to all terms. Only the recombined tests are
combined. No identity between a digit of a sum and a sum of digits
is used.

As in the [constant-column proof](../twoextension/opening.md#constant-columns-need-no-zero-slot),
outside the separately charged $256\cdot33\cdot12/q^4$ event, all
constant columns are zero. Drop those columns from the centered
opening for an upper bound on passing energy. Restrict the
independent reference to the same active subset.

## Dimensions of the linear tests

Write a position as $16j+a$ with $0\le j<8$, $0\le a<16$.
The four entries of $WR$ used by group a are at indices
$2a,2a+1,32+2a,33+2a$. Distinct groups are disjoint. The coefficient
of a physical position on these four entries under all four maps
is the $4\times4$ matrix $M_j$ given by
[the packing formulas](../fewlanes/moments.md#counting-the-incidence)
with only the even or only the odd logical slots occupied.

Let $b=0$ for the first source parity and $b=1$ for the second.
The active output rows for orientation j have parity $c=j+b\bmod 2$.
Within each physical parity the four first rows (row c) form a
basis. For a first row $(A,B,C,D)$ the second row, taken as row
2 if $c=0$ and the sum of rows 1 and 3 if $c=1$, is
$$
   (B,2A,D,2C)\quad(b=0),\qquad
   (A+B,A-B,C+D,C-D)\quad(b=1).
$$
These transformations square to twice the identity, and 2 is
nonsquare since $q\equiv5\bmod8$. Thus for every nonzero frequency
part of one physical parity we have two independent scalar tests,
even across several groups. In one group, stacking any two different
orientations gives rank four on those four input entries. The
[small matrix check](incidence_one.py) verifies all 56 choices.
Multiplication by W preserves all these ranks on R.

For a tuple of two, three or four occurrences take only nonzero
individual frequencies and omit choices giving zero after merging
all equal positions. The test rank is always at least two. Use at
least four when singleton occurrences (positions used just once)
include both physical parities and more than one group. Indeed the
two tests from each parity use exactly the groups left in that
parity after merging. Every nonzero combination of its two tests
is nonzero in each such group by the same basis argument. An
intersection therefore requires identical group sets on the two
parities. If they agree and contain at least two groups, there
are only four occurrences available. Each group must then contain
exactly one orientation of each parity. The stacked rank-four
check excludes an intersection. For a tuple of two distinct
positions of opposite parity in just one group the same check
applies directly. The [atom bounds](masks.md#atoms-of-prescribed-linear-observations)
give entry caps $1/6100$ and $1/18000000$ respectively.

## Parallel active columns

Use this paragraph in degrees three and four when all active
columns of the tuple lie on one line and at least two positions
are distinct. Each pair has a normal with both coefficients nonzero
of absolute value at most 60. Take any nonzero row on the pair in
the affine difference matrix, interchange the entries and negate
one. This bound follows from four taps on differences of digits
of width 15. Apply the fixed-frequency argument to these possible
normals with an extra point cost $6\cdot120^2\cdot12/q^3$ per
tuple. Outside that cost the **same pair ratios** hold on all
four Boolean maps of every individual digit.

In each group retain up to two distinct positions, taking two if
possible. Write n for their total, between two and four. Any stack
of these positions has $2n$ independent scalar readings on $WR$,
by the two-orientation check and disjointness of groups.
If both parities are present among the original positions of the
tuple, all synthetic readings must be zero since the proportional
columns have disjoint output planes across parities. This costs at
most $p_{\min(2n,6)}$ with $p_t$ the rank-t atom bound in the table.

If every position has the same parity, consider all the individual
Boolean readings **before** recombination or taking combinations.
If some reading on the n positions is nonzero, every entry of this
reading is nonzero by proportionality. The entries are integers
of magnitude at most 16 since there are at most four taps on
digits in $[-4,3]$. Up to common sign this gives at most $32^n/2$
possible directions. If all readings vanish use any direction
from this same set. In each case both synthetic rows on the n
positions must lie in this single direction. This imposes
$2(n-1)$ independent equations. The raw upper bound is therefore
$32^n p_{2(n-1)}/2$. The argument requires no information about
the size of the synthetic W.

## Sorting the surviving frequencies

Write $g=d^2-43/2$ for the chosen digit of a uniform field word
and $f=g-\mathbb E g$. Let $a$ be the list of absolute Fourier
coefficients of f at nonzero frequencies. Use the actual
[shared-point bound](../excess/argument.md#the-shared-point).
On the affine span, kernel characters have modulus one and all
other characters have zero expectation. The actual point costs
at most $9\cdot1200^r/q^4$ per ordered monomial of r occurrences
by its Fourier bound. In the independent-coordinate reference
the surviving characters are precisely the ones with zero
merged frequency. They agree exactly with those characters of
the affine span, including repeated positions.

All positions in a retained tuple are active. A degree-one term
or a tuple with just one distinct position needs no extra charge
on the affine span. A singleton whose column lies outside the
span of the other columns forces its frequency to be zero,
which makes the product expectation of f vanish. The independent
reference also vanishes there. The parallel cases above cost at
most 14,000 in degree three and 331,500 in degree four by Hölder
and the [individual digit moments](../fewlanes/moments.md).
The independent reference is zero in degree three with at least
two distinct positions. In degree four it is nonnegative for f,
so these costs bound the required positive excess.

In the remaining cases split the r occurrences into two sets of
independent columns of sizes $(1,1),(1,2),(2,2)$ respectively.
In degree two any split works. In degree three every pair is
independent since there is no singleton outside the span and the
rank is at least two. In degree four there must be at least two
valid partitions among the three pairings. If three columns were
parallel, the fourth would be an isolated singleton unless all
were parallel. Each parallel pair therefore excludes at most
one pairing, and two disjoint parallel pairs exclude the same
pairing.

For each valid split, order the occurrences within each part by
a fixed rule. The kernel condition gives a **partial matching**
between frequency vectors on the two parts. For each vector on
one part the frequencies on the other are unique if they exist,
by independence within that part. The same statement holds in
the other direction. The Fourier weights on the two parts are
a or $a\otimes a$ according to size.

At fixed R we can maximize the charge over all such choices,
retaining only entries meeting the necessary linear tests on R.
For degree four average the matchings over the valid partitions
for each choice, giving each partition weight at most $1/2$.
Keep one fixed split in degrees two and three. This produces
an upper bound depending only on R, since some choice dominates
the actual charge after the polynomial exceptions. For tuples
not present in the active subset we may still use the same bound.

Average this nonnegative matrix over raw R. Its row and column
sums are at most one. Its entries are at most $1/k$ for
$k=6100$ or $18000000$ according to the test rank. In degree
four replace k by $\lfloor2k/3\rfloor$, since each of three
possible assignments to the same entry carries weight at most
one half. This step permits the maximizing assignment and the
active set to depend on the data. It uses only fixed-frequency
atom bounds for each entry.

Use the [sorted bound](spectrum.md) on this matrix. Finally
return from f to g. The mean of g has magnitude below
$2\cdot10^{-6}$, and both functions have magnitude below 43.
Telescoping the products in both laws costs at most
$4\cdot10^{-6}r43^{r-1}$. Allow .001, .03 and 2 respectively
in degrees two through four.

## From tuple counts to the response

Give each occurrence its formal weight $w_i/224$ as in the
[opening calculation](../fewlanes/moments.md#counting-the-incidence).
Enumerate equality partitions of the groups a and all $8^r$
orientation strings. For group multiplicities $s_1,\ldots,s_k$
the denominator is $224^r$ and the numerator sums
$\prod_i w_{a_i}^{s_i}$ over distinct group labels. The
[enumeration](incidence_one.py) uses the earlier merger recurrence
and checks the total weight. The sorted terms use the two resulting
rank classes. Add the parallel bound separately even though only
one type of contribution is needed on each prefix.

These raw means are functions of R only before averaging. Use
[the fixed-mask pricing](../fewlanes/pricing.md#keeping-the-raw-mask-mass)
with the same independent reference and the original L0 transfer
on these nonnegative errors. Each digit occurs twice in columns
96–111. The [price replay](prices_one.py) inserts its own error
at each physical placement. It checks that replacing all errors
by one gives the published aggregate rates for each power.
No dependence assumption between the errors and the actual
column prices is made.

For the point losses use the deterministic maxima in the same
calculation. In degree r the normalized error allowance is
$$
    9\cdot1200^r/q^4
    +12\cdot1200^r/q^3
    +6\cdot120^2\cdot12\cdot331500/q^3.
$$
The middle term sums the individual E1 point failures with their
Fourier weights **before** taking an expectation. For the last
term we may charge the full parallel cost. The Fourier mass bound
for g also applies to f, which has its zero coefficient deleted.
The original $2^{-39}$ allocation separately covers the
constant-column, early noninvariance and source events. The
[replay](prices_one.log) computes the point allowance below one
ppb on the original tariff.
