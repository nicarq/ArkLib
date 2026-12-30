# Unrestricted L3 under the joint law

Run `l3-jointlaw-20261230T082146Z` continues from `960c77a75`
on `akita-offset-completeness`. [Rows 155 onward](l3-backward.tsv)
record this run. Rows 2 through 154 span 2026-12-29T06:44:20Z to
2026-12-30T07:26:10Z. The preceding run starts at row 140.

Use the strict version of [(45)](../research/akita-completeness/original/diagnostics/mask_bands.md),
with its [least count on the required domain](../research/akita-completeness/original/diagnostics/band_rows.md).
Keep the original price outside D, including the separate (33).
The relevant statistic depends on one tape and on the actual masks
shared across positions. An upper bound on an ungated pair, or the
product of two marginal laws, would address a different statistic.

## Source checks and scope

I ran the following queries through the IACR search skill. All three
returned the linked paper first. In each case I checked the PDF against
the catalog SHA-256 before consulting the indicated passage.

* Denseon, limit 22, `formal exact probabilistic analysis finite probability generating functions computing distributions of dependent random variables lattice coefficient tail errors correctness`.
  Graphify, limit 12, `Formally Verified Correctness Bounds lattice probability independence tail convolution moment generating function`.
  [Barbosa et al.](https://eprint.iacr.org/2025/1562),
  [snapshot pp. 10 and 12](http://192.168.1.112:8765/v1/papers/2025/1562/pdf?snapshot=eb35bcb9a32a60e63f04334d13165b98e56f0b1ccc560a5e6c7896dcb0132ab2#page=10),
  `33b9e0eeeb278f50ebfaae5f3b18eb4d156317a2c55c3253abd3b6297da53e6d`.
  Use convolution only where the variables being combined have a
  product law. Distinguish a verified comparison from the external
  numerical evaluation of its terms.
* Graphify, limit 20, `Akita completeness Theorem 10.9 coefficient process rejection probability honest prover retries`.
  [Akita](https://eprint.iacr.org/2026/1983),
  [snapshot pp. 73–74](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=eb35bcb9a32a60e63f04334d13165b98e56f0b1ccc560a5e6c7896dcb0132ab2#page=73),
  `f35c9a3ae56b515789ab8ce90267d34f60785454ef0c75bfcf1470712278d5b5`.
  Take the retry power at fixed history. Keep exceptional mass in
  the prior average. For downstream selection use the local Lean
  first-passing law throughout.

The methods suggested by [generating functions](https://proceedings.neurips.cc/paper_files/paper/2023/file/0747af6f877c0cb555fea595f01b0e83-Paper-Conference.pdf)
and [weighted enumeration](https://web.cs.ucla.edu/~guyvdb/papers/KimmigJAL16.pdf)
suggest retaining any variable used twice until both uses have
been accounted for. In particular, condition on the common mask
before combining the cells of a comparison grid. None of the
papers supplies the missing estimate for the stock experiment.

## First experiments

I first tried a centered moment for an entire raw product,
averaging over a single sum of masks for all its cells. This
overlaps the existing [block estimates](../research/akita-completeness/original/universal/blocklow.md)
and [replica comparison](../research/akita-completeness/original/universal/mask.md).
My exploratory optimization allowed larger low energies when
there were few source rows. A second trial using just the first
two conditional harmonic moments still allowed middle energies
above 11000 for two comparison groups with powers eight and
four. Neither floating estimate is used as a probability bound.
I switched to testing which joint data those calculations lose.

[The equal-pair construction](../research/akita-completeness/original/diagnostics/joint_blocks.md)
uses the stock table but two constructed pre-mask laws. It
separates a loss of dependence information, a factor of 252416
from aggregation, and the one-sided slack in an upper bound.
The even-model lower bound requires no tail inequality. The
odd-model upper bound accounts for the largest possible count.
The common law of two columns does not include the payment
indicator. Neither model has been derived from a native request.

## Applying the price test

[The integer reference calculation](../research/akita-completeness/original/diagnostics/joint_grid.md)
uses the lookup changes themselves. In the test from (52) a
block with 512 field readings per half tolerates losses of
14 words with the global chord, 111 using the selected
addresses, and 218 using the table. A second calculation
covers partitions of the 512 physical columns at different
offsets and rank losses. The debit of at most 2⁻¹⁴⁹ in (54)
applies only to the specified covered histories. Here
"covered" refers to C of that calculation. The original
coverage predicate has not been redefined.

## Removing the cost of low digits on tested histories

[The next comparison](../research/akita-completeness/original/diagnostics/joint_masks.md)
uses earlier marginal or two-product comparisons. The mask
integrals use these comparisons before imposing later conditions
on the setup. In the reduced enumeration 17040 ordered cases pass.
Without an invariant row the joint count can be four when the
product charge is one. The stock replay at residual rank zero
needs the stronger cap among the two tested, with a price
ceiling of 372989004169. This confirms the need to keep estimates
of earlier mass available even when the final conditional law is
fixed. The charge in (55) uses the maximum count on exceptions.
It says nothing about how often the actual offsets and upper
energies violate (56).

## Two products per group without a rank assumption

[The pair test](../research/akita-completeness/original/diagnostics/joint_sources.md)
computes the cost of equal supports for both masks and the
270th moment on the other draws. It works with either two late
products at distinct phases, one fixed nonzero and one late,
or two independent fixed multipliers. Counting only the first
case gives a sufficient cutoff of 936 active blocks with no
native rank requirement. (57) removes a part of (51) at cost
at most 2⁻¹⁴⁸. Three new full fold replays expose certificate
slack in the graph cap alone for every rate and verify the new
bound in those same histories. The replay at native rank 640
retains zero free rank at the image step. The observed direct
prices are below the limit in all three cases. Neither their
sampled values nor the improvement in the bound gives a prior
estimate outside C₂. The 72 axiom reports and the separate
frozen comparator and sweep passed after the three new private
lemmas. The application to the original stochastic law is
written and numerical.

## Removing prefixes before the proposal

[The raw calculation](../research/akita-completeness/original/diagnostics/joint_raw.md)
uses the same 31 signed shifts at all 1024 positions of a row.
It moves the high digits to their actual columns and charges
the two upper digits against a single quadratic bound. It proves
zero contribution to (51) on every prefix passing (60), even
with no nonzero source available for the low test. At the
shift prefix the ceiling for every mask is 130153358671.
With absolute entries the probe in the note exceeds the limit
at every rate. The 31-lag test also fails on the dense prefix,
where the repeated inputs leave a large signed correlation.

I tested the looser continuous bound 224 m² ≤ y² + 448 and a
separate absolute cap for the high digits first. The integer
line test accepts constant pre-mask offsets through 16200 on
the shift input, up from 15700 in the first prototype. An
initial floating transform enumerated one frequency and its
conjugate twice. Reversing the half-step sign made all four
diagnostic totals match exact integer convolution. The committed
calculation uses integers, a direct rotation cross-check and
all 6400 signed pairs in the small example. In a separate
exploration with constant letters at 1 to 96 slots of one
block the raw upper estimate was too large even with actual
small prices. I kept the smaller test cases needed to replay
the distinction between the two correlation bounds. The
private scope has six more clean dependency reports, including
the original digit inequality. The 78 reports, comparator and
separate stock sweep passed. The nine band replays passed.
The library validation at cece95722 also passed with 28354
declarations from 1506 modules.

## What happens when both price tests are enforced?

[The conditional obstruction](../research/akita-completeness/original/diagnostics/joint_gate.md)
uses the actual dense setup observation. At first I lower
bounded a subset of sign words with Z above 5200, used a
supporting line and tried Chebyshev. The resulting probability
above 1/2000 left most of the mask mass unused. Exact support
ordering and the recurrence gave more than .03038 at the old
threshold. Taking 5098 retains all 77618 required raw hits of
the lower profile and raises the probability above .03320.
The grid test uses fourth centered moments of two sums and
a union bound on their failures. Both d = 0 and 1 suffice for
the claimed joint bound. The same two-sided shift at d = 2
no longer sufficed in my prototype.

The affine observation is attained. I also replayed all 300
image products fixed to a common target, at residual rank zero.
Both cases require at least 65556 hits on a set of conditional
mass above 1/32 if those histories are payable via the graph.
This retains the price gate, unlike the earlier ungated test.
A conditional bill outside the graph or a valid independent
coverage argument enters explicitly in (62). The original
distribution of earlier observations remains crucial.

I split the Lean count on History and the scalar power
comparison after a recursion limit combining them by tactic.
All 83 dependency reports passed and the original comparator
controls and stock sweep passed again. The ten band checks and
both uniform-image checks passed. The large count is necessary
on the stated payable event. Its prior frequency is open.

## A prior payment and disjoint parity coordinates

[The parity estimate](../research/akita-completeness/original/diagnostics/joint_parity.md)
uses the original packed raw law to bound a shifted low
response. This pays for the conditional forcing mechanism in
(62) across all eligible locations. At most 2⁻³⁰¹ goes to the
minimum count from exact constant −8 raw cells, even with
the maximum count on the whole earlier exception. The larger
test (63) also covers structured contributions from the other
rows, partial projections and lists of possible offsets.

First I tried the size of the set of high-energy words times
the maximum atom. The exponent near energy 12000 was about
177 before density. The new method gives 213. It uses two
disjoint determining sets in the space of parity checks.
The first greedy orientation rule failed in small dimensions.
The replacement proof picks a split between the direct
summands before accounting for the contribution from the
preceding layer. The corrected algorithm passed the full
8- and 16-site checks. For the pair at upper energy 26000
the decimal prototype gave 173.998 bits before the density
cost. The exact comparison keeps 173. The 80-pivot control
gives 159 at its separately chosen rate.

I also tested the presence of a single nonconstant raw row with
all other rows constant 0 or 8 modulo 16. The shift replay had
630 such positions and the rank-zero replay had none. A single
simple-offset argument therefore misses some important prefixes.
The larger offset list and paired comparisons cannot automatically
be used there either. Their actual hypotheses still matter.
The updated scope has 90 allowed dependency reports and the
stock comparator and sweep passed. All eleven band, three
adjacent-product and six mask-moment replays passed.

## How much energy must a payment with many hits carry?

The [count bound and new price](../research/akita-completeness/original/diagnostics/joint_load.md)
use the same threshold as (61). I compared two relaxations of
the high-low incidence matrix. Summing one charge per possible
high-low pair forces RMS above 6741. A floating optimization
also using nested neighborhoods suggested only a small gain.
An integer example with RMS below 6752 and 65688 possible hits
limits any such gain from the count alone. I kept the simpler
bound and the exact integer test for the original 512 columns.

I prototyped angular majorants of the middle digit square using
cosines at the first four frequencies about 127.5. A trial with
coefficients 29,7,3,1 and a constant majorizing the remaining
pointwise discrepancy used 26.69, above the observed 26.48. I tested
products across 128 cells of positive quadratics in the centered
score, with one shared sum of masks per auxiliary grid. Using
separate bounds per pair of rotations and powers 6,2,2, even
the comparison for a constant profile at linear and quadratic
coefficients 3 and 6 allowed over 10000 per cell. This was a
floating screen. It is neither a certified estimate nor evidence
against a better joint calculation. At large powers, repeating
the most expensive rotation difference is costly. The earlier
[Fourier limit](../research/akita-completeness/original/universal/triple_obstruction.md)
also warns against applying a marginal comparison at each
mode without checking its quantitative strength.

I used the list comparison on low digits first. The exact
calculation supports centering the square, keeping odd list
totals, and paying the common omission before testing the
realized upper energy. The integer density check required
increasing a provisional entry 10722 to 10723. I searched
seeds 0 through 89 for one rank-zero replay distinguishing (57)
from the new price test. For seed 69 the slope-independent
lower bound on (57) and an explicit upper bound on (65) lie on
opposite sides of the budget. I reproduced those inequalities
using integer arithmetic and the decoded masks, with the original
low and upper layout validated against the earlier replay.

Private Lean checks now include the full directed count argument
at 65556 and the upper excess test. The frozen incremental audit
returned 99 permitted dependency reports. The remaining count
still needs the shared law outside the eliminated tests.

## Does integrating all the raw products suffice?

I screened the first harmonic of the input before expanding the
mask signs. On a rank-zero replay the largest squared singular
value went from about 63.2 million to 7.8 million after centering
each row across positions. This was a floating diagnostic. Such
centering would remove an actual common component. I therefore
kept the whole shift and tested the strongest possible raw grid
assumption with other rows allowed to agree.

The search used slot biases, the mean drift, and a penalty for
the estimated cost of passing every coefficient. An initial
choice using the minimum digit in all planes would have put the
opening words outside the canonical field interval. I increased
plane two, repeated that pattern in the response rows, and
searched over eight signed block totals. A Gaussian tail used
in the search is replaced by a tilted binomial bound, exact
colex histograms, a generating function for the block prefixes
and a variance calculation for the projected drift. The two
kinds of randomness are integrated in order. Common masks
are kept fixed before the field packets are combined.

[The calculation](../research/akita-completeness/original/diagnostics/joint_drift.md)
establishes a comparison cost above the combined allowance.
It survives counting a price miss only once and is amplified
further by at least 240 ordered hits. This pinpoints information
lost on the earlier rows. It leaves the stock prior open.
The construction's high plane has energy 56999936. This
exceeds even hbound(110) = 56768605 on the earlier
[high-plane test](../research/akita-completeness/original/universal/anyhigh.md).
The calculation therefore points toward a joint earlier bound
rather than evidence of low admission on a real input.

The frozen incremental check and axiom sweep passed, including
104 dependency reports with only permitted axioms. The Lean
argument for (68) takes a positive unit parameter, instantiated
at 2⁻¹³⁶. The finite product law and numerical lower bound
remain external. No fields of the unrestricted theorem changed.
