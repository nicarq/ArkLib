# Paying for sign fluctuations at the actual earlier offsets

Write C = J 1{outside V} in [(75)](sign_carry.md). This argument
pays the entire count on histories passing a specified test of
the sign increments. It also permits all the [successive mask
exclusions](explorations/core.md) on the remaining histories at
their published integer budget. The principal estimate left open
is stated below.

## The sign experiment

Use the prior, earlier information and actual g from the
[starting mean bound](sign_center.md). Reveal the supports before
the signs. The full proposal passes through the original gates.
In the comparison there are 930 independent fair sign bits before
L₂ passage. One may read them in any prescribed order, including
any invertible binary affine change of coordinates determined
before the signs. For example choose independent rows of the
[energy equations](sign_energy.md), then complete to a basis with
coordinate forms. At rank r each label has 2^(930−r) continuations.
All of them participate. The constant affine term only interchanges
children. Rank zero gives an ordinary sign tree. Neither a low
label nor a choice of supports is resampled to pass.

Retain U, T = 499200000000 and the implication C > 0 ⇒ U > T
from [the two prices](offset_tile.md). This uses the actual
gate hypotheses on D. Let X be any scalar statistic on this tree
and b an upper bound on its sign mean. Use a positive tilt q fixed
before exposing the signs. At prefix p let d be half the difference
of the two conditional means of X. Accumulate

    F(q) = ∑ along the path min(|qd|, (qd)²/2),
    Z(q) = q(X − E_sign X) − F(q).

The latter is the terminal value of a process starting at zero
and moving by ±qd minus the fee at the current split. Its exponential
is a nonnegative supermartingale since cosh(x) ≤ exp(min(|x|,x²/2)).
This keeps the sign choices shared between every rotation, carry
and column. The means are over the original fair descendants
without the gate indicators. Those indicators stay in C.

On a history for which

    U − X + b + (129 + F(q))/q ≤ T,                             (*)

positive C forces Z(q) ≥ 129. The probability is at most 2⁻¹⁸⁶.
The bound holds for the union of at most 4096 predeclared
statistic and tilt pairs at cost 4096·2⁻¹⁸⁶ by summing exponentials.
The choices can depend on earlier data and supports. Searching
different orders after seeing signs consumes additional tests.
Every quantity on the left is computable on a single path.
Controlling its distribution on the prior is a separate problem.

Two uses of the test are compared.

* For one column at a time take X = Rⱼ and q = 2⁻ⁱ, i from 0 to 6.
  Outside the union of score events each Rⱼ is bounded by μⱼ plus
  the smallest of its seven allowances (129+F)/q. Use the actual
  mean and round down the sum, or round the allowance upward and
  use the [integer price envelope](sign_center.md). Thus, if the
  resulting price clears T on a positive history, at least one of
  these scores pays for it.
* For joint pricing let vⱼ(r) = Vⱼ(gⱼ+ceil(r/50)) with saturation.
  Take aⱼ = (vⱼ(23196+h)−vⱼ(23196−h))/(2h) for h = 2000 or 6000.
  Use X = ∑ aⱼ(Rⱼ−23196) and q = 2ⁱ/(8·10⁹), i from 0 to 7.
  Use either the exact b = E_sign X or b = max(aⱼ) Λ on the
  good grids. The difference U − X keeps the entire nonlinear
  remainder including rounding. There is no assumption of
  convexity, differentiability or independence of the prices.

The two families together use 3600 tests for one choice of order.
The comparison uses alternatives in separate experiments. It never
combines their results at the cost of a single order.

## A common constraint on charged edges across sign completions

Choose one minimizing graph deterministically on each required
assignment. Decompose C into its counted ordered edge indicators.
This is the [edge version of the exclusions](explorations/core.md).
For **each** fixed ordered pair we may include another three tests
alongside the 3600 common ones, still below 4096. Apply the tree
bound with terminal cap one, then sum over 512·511 ordered pairs.
This spends exactly the same upper allowance. No graph is replaced
by a minimizer chosen on a filtered set of hits.

For edge (i,j) take X = Rᵢ + Rⱼ. A charge requires X ≥ 58302.
At each split use d for this sum, including both signs of the
column increments. For h > 0 set q = 258/h. The sign allowance is

    A(h) = h/2 + ∑ min(|d|,129 d²/h).

Use h = 11910 and 5955, and the actual gap
58302 − μᵢ − μⱼ when positive. These choices are fixed before
the signs. When the actual gap is positive and A(gap) ≤ gap,
the hit forces Z ≥ 129. More generally any surviving edge requires

    eᵢ + eⱼ > 11910 − A(h)

for each used h, since the two starting means sum to at most
46392 + eᵢ + eⱼ. The same e works for **every** sign continuation
at this earlier history and support. For each unordered pair
maximize the positive part of the right side over all its surviving
continuations and both orientations, with zero for an empty set.
Call this demand Dᵢⱼ. For arbitrary nonnegative weights p on
unordered pairs with total incident weight ≤ 1 at every column,

    ∑_{i<j} pᵢⱼ Dᵢⱼ ≤ ∑ⱼ eⱼ ≤ Λ.

This follows by summing the endpoint inequalities. In particular
one may use a matching whose witnesses come from different masks
on this same support. Do not combine witnesses across different
supports under a common e.

There is a separate deterministic check even before observing
the path. For all pairs with μᵢ + μⱼ ≥ 58302 use demand 11910,
including pairs not charged anywhere. Use the larger demand on
each pair when combining checks. Taking weight 1/511 on every
such unordered pair bounds their number by floor(511 Λ / 11910).
With nine whole grids and no missing positions this is **3243**.
Any matching of them has size at most six. With missing positions
use the actual Λ or actual means. This limits the possible
histories with large starting means independently of sign rank.
A count of 3243 by itself would be much too large for (75).

## Combining charges

Drop bad grids, then remove each charged edge on the score events
for that edge. Apply the [iterated exclusions](explorations/core.md)
to each remaining edge set with the original pairing representation.
Write K for the number of surviving charged edges.
This order ensures that every required alternative itself passed
the grid checks and avoided the score events. The exclusion bound
holds for every such starting count. Never condition the fair
sign mean on membership in the survivors. For any request,

    E C ≤ E K + 512·511 (2⁻¹⁷³ + 4096·2⁻¹⁸⁶)
              + 4938 / (1000 · 2¹⁵⁰).

The new two terms inside the parentheses together cost less
than 47/1000 in units of 2⁻¹⁵⁰ after multiplication. Hence

    E K ≤ 4056 / 2¹⁵⁰  implies (75).

The new starting mean and score restrictions are free at this
integer precision. This discharges the contribution of the bad
grids and detected fluctuations, **not** the displayed premise.
If using the successive exclusions elsewhere, count them only
once. The submeasure keeps the shared tape, points, earlier and
current passage, coverage, q₀, both prices and the exact minimum
ordered count. No probability is divided by the surviving mass.
The bound precedes first-passing selection and leaves (33) and
all L₄–L₆ retained costs unchanged.

## Computing the path exactly

Run `python3 -B diagnostics/sign_center.py` and, with NumPy available,
`python3 -B diagnostics/sign_score.py` from original. The
[prototype](sign_score.py) regenerates the [first replay](residual.md)
and [dense lift](joint_gate.md) and uses Random(69) words.
Both checks use the actual opening, 300 images and fixed bit
allowance. They compute the full low equations and enumerate
all 256 completions after fixing every sign except the first
eight taps of row 25. The ordinary order and the independent
low equations completed by sign bits are compared on this suffix.
The checker verifies the low-energy residues on all completions,
the direct convolution at both ends, equal sizes at every split
and the telescoping column means.

For the full dense path use scalar convolution backwards. Remove
zero coefficients from each letter, keeping their original sign
indices for realignment. If D = ∑ |c| over the remaining terms,
tabulate the three digit squares separately at −D,−D+2,…,D.
To sum over the last sign with magnitude a replace each entry k
by entry k plus entry k+a, retaining the initial D−a+1 entries.
The next D is D−a. The actual prefix index is the sum of positive
signed terms still present. Thus the chosen child sum doubled
minus the parent sum, divided by 2ⁿ after summing n signs, gives
the exact signed increment. Terms from every letter sharing the
same sign are added together **before** taking its fee.

The implementation packs entries into an integer. A field width
of the original nonzero term count plus 12 bits suffices, since
even the extended high digit has square below 4096. Extra entries
beyond the retained range cannot affect any subsequent valid
index. The common denominator 2⁹³⁰ allows additions across
letters with different numbers of nonzero coefficients. Reuse
identical source columns. The full calculation checks every one
of the 512 increments at each of the last eight splits against
the independent enumeration in the matching order. It checks all
512 exact starting means for equality in three orders.

## Results and decision

The entries below are **allowances**, rounded upward, for h = 2000.
Suffix values omit the fees on the first 922 splits. They are lower
bounds on the corresponding full allowances before rounding.

| Replay | Full energy rank | Rank on eight signs | Ordinary suffix | Affine suffix |
|---|---:|---:|---:|---:|
| First | 929 | 8 | 10510339414 | 9558856466 |
| Dense | 80 | 0 | 80440808663 | 80440808663 |

On the first replay the offsets range from 427 to 623. With the
nine whole grids available there, the integer envelope allows a
common increase of 3249. The largest individual suffix allowance
rounded up is 2961 in ordinary order and 2659 in affine order.
The other 922 fees were **not** computed on this replay.

On the dense lift the offsets range from 390 to 677. The price at
the exact starting means is 350711568163. The actual U is 409307275505.
The following table uses all 930 increments and the exact starting
means. The order in the first row leaves the eight selected taps
last. The next two move all of row 25 before or after the other
rows, keeping the natural order inside each part.

| Order | Separate column upper price | Joint allowance h = 2000 | Joint allowance h = 6000 |
|---|---:|---:|---:|
| Eight last | 2691891063287 | 297292733825 | 345171341826 |
| Row first | 2394951723517 | 273412922604 | 317468429483 |
| Row last | 2353799885721 | 273723615389 | 317758699807 |

For h = 2000 the available amount T−U+X−E_sign X is below
108024176688. Even the best full allowance above exceeds it by
over 165 billion. Using the suffix alone would have hidden that
gap. The actual proposal has zero count already by U ≤ T. Its
large fees measure slack of the comparison and say nothing about
a lower bound on failure or on E K. The original
[constant-cell mechanism](joint_parity.md) has a separate earlier
obstruction to occurring frequently.

The full eight-last path gives 116544 ordered raw hits on this
proposal. Of these, 104314 have μᵢ + μⱼ ≥ 58302. For the rest the
actual-gap test detects zero. The fixed h tests give positive
demands on zero and 546 ordered hits respectively. These statements
are checks on raw hits before the graph and gates. The observed
price already gives C = 0.

More importantly, a greedy matching of **172 disjoint pairs**
with starting mean sum at least 58302 forces total positive
column excess of at least 2048520. The actual sum of
(μⱼ − 23196)₊ rounded down is 2658917. The prototype finds
3,2,1,1,6,2,2,2,3 nonzero whole products by interval on this
lift. Nonzero products cannot come from structurally zero rows,
so one may cover the positions with at most nine whole grids.
Their budget is only 75600. **This earlier history and support
therefore lie in the already charged grid exception.** This is an
implication of the earlier bound and exact sign calculation, not
a probability estimate from a replay. The check says nothing
about all other supports at that tape.

The next estimate needed is the original prior mass of *simultaneously*
large nonlinear remainder or accumulated fees on the surviving
costly masks. For example every surviving positive mask must have
U−X+b+(129+F)/q > T for each joint test, while satisfying the
earlier mean restrictions and having the required costly alternatives
on the same earlier data. Bound these quantities together with the
multiplicity of repeated earlier cells. A uniform claim that a
favorable price at the starting means suffices would lose the
shared movements demonstrated in the table. No estimate of that
remaining mass follows from the two replays.

## Verification scope

[SignScore.lean](SignScore.lean) is a standalone private diagnostic.
After the original check has built its local modules, the following
runs it from original with OUT set to that check's output directory.

```sh
export LEAN_PATH="$OUT/lean:$(printf '%s:' ../../../.lake/packages/*/.lake/build/lib/lean)"
lean -j2 -DautoImplicit=false -DwarningAsError=true diagnostics/SignScore.lean
```

The tree inequality `tree_pay` assumes the two branch identities,
a bounded terminal charge and detection on its positive leaves.
At zero initial scores and at most 4096 tests it gives the stated
payment. `score_center` proves the weighted implication from the
mean bounds. `score_detect` verifies (*) and `score_budget` combines
the conditional payments including the residual hypothesis.
`edge_detect` derives the mandatory endpoint excess on an unpaid
hit. `edge_capacity` proves the fractional matching bound from the
individual endpoint constraints. `edge_limit` checks the numerical
cutoff. All seven report only propext, Classical.choice and Quot.sound.
The original comparator controls passed using matching cached
modules and the six frozen input digests. The target remains open.
The grid analysis, identification of the stock sign tree and
the numerical path computation are outside these Lean lemmas.
