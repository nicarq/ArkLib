# What can go wrong with a fixed high-plane allowance?

[Main result](argument.md) · [setup and packing replay](prefix.py) · [conditional count](walk.py) · [synthetic control](walsh.py)

## A prefix in the support of honest executions

Use the same 14-entry root, zero point, direct openings, endpoints and first two challenge tapes as [the earlier construction](../reachability/prefix.md). It also specifies the L2 challenge. The root is fixed before setup. The statement is about support in the independent ideal coefficient and fresh-label model. There is no concrete seed or serialized proof here.

Keep the earlier scalar values at the constant terms of small slots 341, 651 and 36810. With $q=2^{32}-99$ set $x=-2022213768$, whose eight balanced base-16 digits are seven copies of $-8$ and a final $-7$. For $r=0,\ldots,9$ and $t=0,\ldots,127$ satisfying $4\mid t$ or $t\ge64$, put $x/2\bmod q$ at $128(1024r+752)+t$ and $x\bmod q$ at $128(1024r+235)+t$. Unlisted addresses are zero. Each specified word has positive probability as before. Just the 1,603 prescribed nonzero words have joint probability less than $2^{-48090}$ since $1/q+q/2^{64}<2^{-30}$. This upper bound applies to this particular setup prescription. It gives no estimate of the mass of other ways to reach a similar input.

The independent [Rust-based reconstruction](../independent/audit.py) and [Python checker](../reachability/check.py) agree on the entire main L4 input for the prescribed first challenge at L3. The replay checks the common address space, earlier formal cancellations and zero B products on all active earlier columns. Earlier Z and T nonzero counts are $(6,2),(2,4),(186,1600)$. L2 sources at block and column pairs $(7,752)$ and $(21,235)$ have coefficients 2 and 1. Their products and trace packing give the following S3 rows, numbering from zero.

* Rows 0 through 5 have one occupied position each. The set of positions is $\{51,179,193,208,321,368\}$.
* Row 7 at positions 288 through 367 and row 9 at 384 through 463 have constant physical polynomials in the sense that **all 128 coefficients are equal**. Each run repeats the eight digits ten times. Drop the collision at 321 from the lower count, losing a single $-8$ copy.
* All other positions vanish. Even the sum of the 31 largest absolute coefficients per contributing row is at most 279 at every position. Hence every L3 tuple fits the two-digit encoding. L3 is on the unfiltered route. Its first response passes the encoding gate for this prefix.

This leaves two independent signed challenges on 79 and 80 clean positions. The same challenge is used at every position in its row.

## Counting entire sign paths

The [unfiltered stream](../refs/stream.rs#L10) gives $2^{98}$ equiprobable colex ranks and 31 independent signs per row. Restrict each support to the first $n$ positions, with $\binom n{31}\le2^{98}$. This is exactly an initial interval of ranks. Given that interval, hold the signs fixed in increasing support order. Write $S$ for their total and $s_k$ for the partial sum of the first $k$ signs. At coefficient $i$ let $k$ denote the number of occupied support indices at most $i$. Negacyclic wrap gives multiplier $y_k=2s_k-S$ on a flat polynomial.

Set $d(x)=\lfloor(x+16)/32\rfloor$. The contribution per unit weight across all clean positions of one row is
$$
 f(y)=a\,d(-8y)^2+10\,d(-7y)^2,\qquad a=69\text{ or }70 .
$$
For each $k$ the sum over coefficients of weight times number of supports is
$$
 c_k=\sum_{i=0}^{127}w_i \binom{\min(i+1,n)}k\binom{(n-i-1)_+}{31-k}.
$$
Consequently $64\sum_k\lfloor c_k f(y_k)/(64\binom n{31})\rfloor$ is a **lower** bound on the mean clean energy for these signs over allowed supports. At fixed final positive sign count the dynamic program propagates the number of paths by current positive count and accumulated integer score. It checks each final count against its binomial coefficient and each histogram against $2^{31}$.

For a pair of sign paths with combined mean lower bound $b$, the clean energy lies below or at $M=2212224$ by maximizing the scalar costs. Its chance to exceed $t$ is at least $(b-t)_+/(M-t)$ by splitting its mean at $t$. Sum numerators over all sign pairs using the two histograms and cumulative suffix sums. Multiply by $\binom n{31}^2/[2^{258}(M-t)]$. Powers below are rounded downward from [exact rational lower bounds](walk.json).

| Threshold $t$ | $n$ | Sum of positive excesses | Probability of $H>t$ given the prefix |
|---:|---:|---:|---:|
| 850,000 | 110 | 12,107,712 | $>2^{-74}$ |
| 1,208,659 | 78 | 379,060 | $>2^{-116}$ |
| 1,300,000 | 70 | 381,312 | $>2^{-128}$ |

These are different support restrictions giving separate lower bounds. They rule out a universal $2^{-170}$ high-plane tail at those thresholds after every honest prefix in this model. They do not rule out an average bound, contradict a theorem assuming a support test, or show that L4 fails.

## The sum of the planes behaves better

Write $f_2(z)=\mathrm{bal}_{32}(z)^2+d(z)^2$. On the 139 clean copies of $-8$, the multiplier is odd so the low digit has magnitude 8. Maximization over odd multipliers through 31 gives $f_2\le128$. The 20 clean copies of $-7$ give $f_2\le250$. The six exceptional positions have $|z|\le279$ and $f_2\le337$. Thus
$$
 U+H\le224(139\cdot128+20\cdot250+6\cdot337)=5558336 .
$$
At the exact prescribed setup, T3 is a function of S3 and setup, independent of this L3 challenge. Its measured digit energy is 14,336. With the prescribed zero endpoint the partials vanish. Even charging 49,152 for every possible suffix, the total is at most **5,621,824**. Allowing arbitrary partials instead adds at most $8\cdot344960$ here.

## A larger class, with setup reuse and row collisions

Predeclare at most four physical polynomials per row and position. Each has all coefficient magnitudes equal to an integer between 1 and 8, with any predetermined sign pattern. The choices may differ by row and position. Allow the following **after** setup, including dependencies among every choice.

* Up to two rows may each contain at most 92 entries selected from these per-position lists. Locations may coincide across rows.
* Up to six other rows may each contain one arbitrary legal packed entry. Remaining rows vanish.

For example, four flat choices with coefficients $\pm7,\pm8$ cover the preceding example. The dictionary at a fixed row index has size at most $1+512\cdot16^{128}+\sum_{i=0}^{92}\binom{512}i4^i<2^{528}$. This accounts for arbitrary row indices as each index admits all roles. Under uniform setup a fixed nonzero row has a unit pivot by [the short-unit argument](../extension/notes.md#why-a-row-suffices). The earlier single-row bound at 1,290,000 costs less than $2^{-754}$ per fixed row. Apply it simultaneously over the dictionaries at all 12 indices before passing to the ideal setup. Neither fresh pivots after observing the input nor independence between rows are needed.

For a selected response at a position without a sparse exception, a single contribution is a fixed magnitude times an odd signed sum of 31 ones, so $f_2\le250$. With two contributions, $-496\le z\le495$ on success and $f_2\le481\le500$. Charge 250 to each occupied entry in either case. At most six exceptional positions cost at most 512 per scalar on success. Hence off the image exception,
$$
 E \le 224(184\cdot250+6\cdot512)+8(1290000+344960)+49152=24120960 .
$$
This leaves 79,040 below the earlier 24,200,000 admission cutoff. The [earlier transfer and retry argument](../extension/notes.md#transfer-to-the-ideal-setup-law) applies directly. For completeness the uniform setup exception is below $12\cdot2^{528-754}<2^{-222}$. Hölder with the eighth likelihood moment below 4 makes it less than $2^{-194}$ in the independent ideal model. Add $(971/1000)^{4096}$ for all L4 attempts under the earlier covariance, packing and sampling assumptions. This gives joint probability below $2^{-170}$ of reaching this class, selecting at L3 and exhausting L4. There is no bound here on the frequency of membership, L3 exhaustion or later folds.

## Separate synthetic control against the old raw test

[Walsh construction](walsh.py) · [exact output](walsh.json). This is a locally encodable S3 array. Honest reachability is unknown.

Use complete rows 7 through 10, which occupy T2 indices 34 through 289 inclusive. All other entries vanish. At row offset $r=0,\ldots,3$, position $j$ and coordinate $k$ use
$$
 A_k(-1)^{\mathrm{popcount}((128r+k)\,\&\,j)},\qquad
 A=(3^{[4]},4^{[12]},14^{[48]},4^{[16]},0^{[48]})
$$
where brackets denote repetition. The inverse packing yields digits of magnitude at most 7. Recombining each group of eight yields a centered scalar of magnitude at most 2,004,318,071. The independent tensor map checks the packing.

At fixed output coefficient distinct row and rotation pairs access distinct Walsh columns, orthogonal over the 512 positions. Wrap signs and magnitudes are constant across positions. Squared magnitudes sum to 2,473 in each residue class modulo four, so the weighted Gram is diagonal on every support tuple and $W=4\cdot31\cdot512\cdot7\cdot2473=1099040768$. This passes the older 1,100,000,000 test. It exceeds $(\sqrt{1024\cdot850000}+\sqrt{11000000})^2$, so $U\le11000000$ forces $H>850000$.

For each output coordinate the signs absorb the Walsh and wrap signs. The script splits the colex interval into initial combinations and pinned larger sites. It counts the signed sums by subset size and sum and convolves the resulting law four times. Coefficients use disjoint 136-bit slots for one row and 520-bit slots for the fourth power. Total mass checks rule out carries. No independence between output coordinates is assumed. The exact marginals give $\mathbb E U\le9805826$, $\mathbb E H\ge1082858$, and an overflow union bound below 0.011413. Markov for $U$ and subtracting overflow gives probability greater than 0.097148 of first-trial success with $U\le11000000$ and $H>850000$. Using $H\le1452800$ from the raw norm and the worst low digit, the high-plane mean alone gives probability greater than 0.374881 of first-trial success with $H>850000$.

This control rules out deriving the new cap solely from the old Gram and low-plane bounds plus local encodability. It says nothing about how often this array is produced, or about the fresh-row comparison on the separate 56-entry family.
