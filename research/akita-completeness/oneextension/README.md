# A single unpaired lane suffices

Fix an admitted input with a common nonzero digit row repeated at
all 1,024 root positions. Fix any ordinary query before the shared
ideal setup and honest proposals. The row has 2,560 digit columns
with horizontal period p, truncated at the end. Suppose just one
of those columns has a nonzero lane whose mate in that column is
zero. The more general span condition below also suffices.

On the [unchanged 73,231-byte schedule](../refs/schedule-catalog.tsv#L94)
write $D_*=10^9\mathbb E[1_{R_2}D]$ for the
[original response charge](../residualrank/response.md) and $H_3$
for reaching L3 and exhausting its 4,096 proposals. The following
joint bounds already include the response.

| Digit-column periods | $D_*$ at most | $\Pr[H_3]$ at most |
|---|---:|---:|
| 1–10, 12, 14, 16, 18, 20, 24, 28, 32 | 261,736 | 0.003954426 |
| 36, 40 | 265,058 | 0.003957371 |

These results cover **every input of old lane rank at least one**.
They also cover rank zero under the same span condition. In
particular the lane may have all its coefficients even and the
column may have large high digits. The old lane rank is the
[modulo-19 list test](../fiveactive/sources.md#the-root-test).
It is separate from the two large-field root ranks, both one here,
and from the 36 individual image ranks.

If the row signs instead repeat after 16 positions, take the
[signed-copy hypotheses](../signedcopies/rows.md) with the same
span condition. For periods 1–10, 12, 14, 16, 18, 20 and 32 the
bounds are **274,412 ppb** and **0.003966253**. The signs can be
any such fixed pattern for which the signed input is admitted.

## The span condition

Write a digit column $P_j(X)$ as
$\sum_{h=0}^{31}X^h P_{j,h}(X^{32})$. Let $F=\mathbb F_q$ for
$q=2^{32}-99$ and $S=F[Y]/(Y^{64}+1)$. Form the F-linear span in
$S\times S$ of
$$
        (P_{j,h},P_{j,h+16}),\qquad 0\le j<p,\quad0\le h<16 .
$$
It suffices that this span contain $(W,0)$ or $(0,W)$ for any
unit $W\in S$. Each nonzero **original** lane is a unit by the
[short-pair argument](../retained/argument.md#scope). Indeed
in either degree-32 factor each coefficient pair of magnitude
at most 64 is detected since $2\cdot64^2<q$. A single unpaired
lane therefore works in either orientation. The old rank-one
hypothesis gives at least one nonzero lane with its mate zero
by construction of the old list.

For example, two columns with the pairs $(1,1)$ and $(2,1)$
give a unit by subtraction, even if no individual lane in the
row is unpaired. Taking these as the only nonzero pairs in a
period-two row gives old lane rank zero. The input is admissible
since all digits are nonnegative and at most two, even after
recomposition. A common scalar pair $(1,1)$ alone fails the
span condition. The argument here leaves arbitrary such paired
rows open. Some have [separate earlier estimates](../fewlanes/README.md).

## How the opening bound works

The [mask argument](masks.md) first proves the necessary early
noninvariance for **every nonzero row** in all twenty periods.
The selected early and late product estimates therefore use the
[previous source proof](../fiveactive/sources.md#two-early-rows-and-ten-late-rows)
from that point onward. Use the
[signed projection](../signedcopies/rows.md#ten-late-products-with-the-early-products)
if the signs vary. Only the remaining openings in columns 96–111
need the lane condition.

At a fixed opening frequency, the constant across all affine
difference rows must also survive recombination of the eight
digits and four basis arrays. Its Boolean specializations force
all six previous digits to vanish under the frequency, apart
from a small point error. This yields
[two or four linear equations](opening.md#dimensions-of-the-linear-tests)
in the raw mask sum. Each prescribed system has small probability.
Averaging the surviving frequencies gives a matrix with row and
column sums at most one. Its entry bound makes a
[sorted Fourier estimate](spectrum.md) possible without requiring
every four-column projection to have full rank. Parallel active
columns are counted separately. The proof keeps the common points
and every original stopping condition in the claimed experiment.

Use the [actual placements and rates](opening.md#from-tuple-counts-to-the-response).
The prices before split-image corrections are as follows, in ppb.
Direct exhaustion is a separate bound with the original guard.

| Early products | Earlier support | Response | Direct exhaustion |
|---|---|---:|---:|
| Separate pairs | General | 261,736 | 4,308,452 |
| Separate pairs | Even | 209,993 | 3,943,459 |
| Three templates | General | 97,324 | 3,106,183 |
| Three templates | Even | 87,443 | 2,838,614 |

Even support requires every nonzero exponent in the digit
polynomials to have residue below 16 modulo 32. The
[three-template comparison](../fiveactive/moments.md#local-projections)
is available, for example, at period one if some coefficient
survives modulo three. The theorem uses just separate pairs and
general support. The added response charge in that line is
74,253 ppb over the 187,483 ppb independent reference.

## Image comparisons and exceptions

Use the [first 280 outputs](../signedcopies/body.md),
[block 15](../signedcopies/point15.md), and the last-block
[periodic](../signedcopies/tail29.md) or
[cyclic](../cyclic29/README.md) comparisons for the unsigned cases.
For period-16 signs use the [four half comparisons](../signedcopies/sixteen.md)
instead at the first four positions of block 29. Each comparison
acts on the retained raw submeasure at fixed prospective passing
L0 masks. All image exceptions keep their unconditional charges.
The nonconstant early row gives the
[weak-block witness](../fiveactive/README.md#combining-with-the-300-images)
for either weak block even when its entire source would otherwise
vanish. The selected image exceptions, including the uniform
zero-half omission, fit the existing $5\cdot10^{-12}$ allocation.
The [early loss and constant-column exclusion](incidence_one.py)
fit the existing $2^{-39}$. No extra hypothesis on the realized
masks or the queried points is imposed.

The new costs use only columns 96–111 and preserve the same
sorted factors or their deterministic maxima. Apply
[the split-price conversion](../splitprice/README.md#reusing-response-estimates).
For the general separate-pair profile with whole price R the
joint bounds in ppb are $3692690+R$, $3695278+R+1+356$ and
$3703077+R+2+1438$ for zero, one and four splits. The separate
response bounds at positive split counts are
$\lceil1.010414R\rceil+240+356$ and
$\lceil1.040720R\rceil+580+1438$.
The [combined log](combine.log) includes all four profiles.

## Verification

Run `bash check.sh` with Python 3.11 or later and Lean 4.36.0
with Mathlib. The parent directory
is the research root by default, with SRC and FEW overrides
for the archive root and the fewlanes calculation. The replay
rebuilds the actual tariff, checks the integer spectrum and
incidences, integrates the physical column rates and reads the
earlier split prices. [Independent controls](controls_one.py)
check the transform through the third difference of the digit
polynomial, enumerate toy tensor thresholds explicitly and
reconstruct the two physical maps and formal group probabilities.
[Lean](SortedCap.lean) checks the comparison matrix on all prefix
rectangles and its bound for two sorted vectors by Abel summation.
The [audit](axioms.log) covers all four statements. The spectrum
enclosures, atom estimates and probability arguments are written
proofs with finite checks.
