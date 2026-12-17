# Carrying setup randomness through the first folds

Private research draft, 15 December 2026. Goal: prove the average completeness condition of [Akita, Theorem 10.9](https://eprint.iacr.org/2026/1983#page=73) at the scheduled proof length. The bounds below concern the pinned [30-variable fp32 dense profile](../witness/input/fp32_dense.aks). They use one setup tape at every level. No new message, challenge, rejection rule or proof byte is required.

## Result and limits

Write T1 for the 110 inner matrix images at L1. Their balanced base-16 digits become part of S2, the physical L2 witness. Write T2 for the 30 groups of ten inner images at L2 whose base-16 digits enter S3. Energies below count the **packed** digits in the receiving witness. L0 is the root. Number rows starting at zero.

For any fixed honest full-field root and opening point independent of the setup, under the experiment below, the joint probability of reaching the relevant steps and exceeding any of the following applicable energy bounds is **below $2^{-184}$**. A later failure or a failed rank test is never conditioned away.

| Scope | T1 energy, all rows | T2 input block indices covered | Combined energy of covered T2 entries |
|---|---:|---|---:|
| Every such root | 78,011,008 | 12, 13, 16 through 22 | 4,041,000 |
| Every root meeting the local tail rank test | 78,011,008 | 0 through 5, 10 through 14, 16 through 28 | 10,776,000 |
| The [aligned root](../compression/examples.md) where T0 reveals all of A2 | 78,011,008 | 0 through 5, 10 through 13, 16 through 28 | 9,878,000 |

The two special classes are alternatives. Individual upper bounds are 449,000 per covered T2 block, with one deterministic zero in the aligned example. The probabilities are over the ideal setup and honest draws for each fixed request. They do not allow a request selected after looking at the setup. They do not describe the law after conditioning on a full transcript, or assert joint independence across blocks. In particular they cannot simply be substituted for the 256 **jointly** fresh T2 polynomials in the [earlier L3 calculation](../selection/transition.md). The full completeness question remains open.

[All arithmetic](bounds.json), [block sets](blocks.json), [aligned checks](aligned.json) and [verification record](review.md). The proof combines a finite argument, papers and code inspection, and exact integer/rational calculations. Only the two general counting lemmas have been checked here in Lean.

## Probability model

Use the single-group, one-chunk, direct transitions with fixed setup-independent root and ordinary opening point, independent ideal oracle draws for fresh labels, the unfiltered early challenge laws below, and the source and witness maps in Sections 4 and 5. Take the input and all non-response coins at the required earlier sites as fixed when bounding a marginal in the one-draw experiment. On this route the next ordinary point is the freshly drawn sum-check endpoint, as in Figure 4. In particular the root response and the partials (57) are determined by the root, the appropriate point and the challenges. Commitments, quotient witnesses and subsequent compressed payloads are **not** treated as independent of setup. Where their values need not be bounded, we drop restrictions on them by a nonnegative upper bound.

First use a uniform flat setup tape $U$ of field scalars with $q=2^{32}-99$. The final change of measure uses at most $2^{23}$ independent scalar addresses with individual total variation at most $q/2^{64}$ from uniform, as in the [earlier transfer argument](../extension/notes.md). The same address always has the same value. This is the random-oracle experiment, not a claim of independence for the output of a fixed deterministic seed.

## First passing draws at L0, L1 and L2

For each of the first three levels the scheduled route is coefficient-only. The [admission code](../witness/input/fold_grind.rs#L453) uses the asymmetric [representable interval](../independent/sources/akita-params/src/sis/decomposition_digits.rs#L54). The [stream](../refs/stream.rs#L10) uses unbiased signs independent of position ranks. The unfiltered attempt cannot deplete a rejection pool. Reserve all required fresh draws independently in advance. The bound concerns the response predicate, so any additional abort on the way to a later step may be dropped for a joint upper estimate.

| Level | Coordinates | Integer interval | One-draw probability of any overflow, upper bound |
|---|---:|---|---:|
| L0 | 5,242,880 | $[-149796,112347]$ | 0.0032792826 |
| L1 | 524,288 | $[-2184,1911]$ | 0.0000000015 |
| L2 | 131,072 | $[-2184,1911]$ | 0.0047198061 |

For each output scalar fix the supports. Its terms have independent signs, including when negacyclic wrapping changes a sign. At L0 the squared weights sum to at most $1024(31+4\cdot10)64^2$. At L1 the bound is $110\cdot31\cdot4^2$. Bound each one-sided tail at the first excluded integer $t$ by $\exp(-t^2/(2V))$ for that squared-weight bound $V$, then sum over signs and coordinates. This argument does not need independent output scalars. All worst-case absolute sums fit below $q/2$.

At L2 every source polynomial is the [trace packing](../independent/sources/akita-types/src/field_reduction.rs#L362) of 128 logical digits of magnitude at most 8. The squared weights are $1,2,2,2$ on each logical group of four by $(a-b)^2+(a+b)^2=2(a^2+b^2)$. Hence the squared norm is at most 14,336, and the maximum magnitude at most 16. Decompose the first $2^{98}$ colexicographic supports into disjoint sets with $k$ chosen uniformly out of the first $n$ positions and the remaining $31-k$ fixed, as in [the earlier derivation](../selection/selection.md). For $c=\cosh(16\theta)$ the one-block signed exponential moment in each such set is bounded by
$$
 c^{31-k}\left(1+\min(1,56/n)(c-1)\right)^k .
$$
To see this, integrate signs and average the product of $k$ cosh values without replacement. The normalized elementary symmetric mean is at most the $k$th power of the arithmetic mean. Pair-averaging any two nonnegative entries at fixed sum only increases the symmetric sum, since only their product term changes. Equivalently maximize on the compact fixed-sum simplex and choose a maximizer of minimum squared norm, forcing all entries equal. Convexity of $\cosh(\theta\sqrt{x})$ by its series bounds each entry by the chord between 0 and 256. The total squared weight of the available entries is at most 14,336, giving the displayed bound.

Average by $\binom nk/2^{98}$ and take the larger of this and the full-shell bound $n=128,k=31$. Raise to power 30 for the independent input-block challenges. Apply the two exponential tail tests at $\theta=0.018$ and $0.0206$ for thresholds 1,912 and 2,185, then sum over output positions. [Bounds](bounds.py) round exponential factors outwards. The tests recalculate the values separately at 80 decimal digits.

For a fixed setup and earlier prefix with pass probability $p>0$, the subprobability of selecting an individual passing candidate in $N$ tries is its one-draw mass multiplied by $\sum_{i<N}(1-p)^i\le1/p$. Apply this inequality sequentially and retain only the passing constraints actually needed. The density multiplier on events of the selected challenge **values** and independent later draws through L2 is at most
$$
  \prod_{h=0}^2(1-\beta_h)^{-1}\le 1.008048
$$
for the three overflow bounds above. Earlier stopping or fewer attempts only reduces this upper bound. The statement does not compare counters or the rejected tapes with a one-draw transcript. It also leaves all dependence of the source on the shared setup intact. The per-level response-exhaustion probabilities with 4,096 attempts are each below $2^{-28672}$, since all three one-draw bounds are strictly below $2^{-7}$. This conclusion uses only the coefficient conditions and the stated fresh attempts.

## Local linear observations

For one target row at a time, expose only the linear outputs needed to construct it. Write $L$ for this list of observations and $s=s(LU)$ for that row. Conditional on $LU$, the remaining setup is uniform on a translate of $\ker L$. A second linear map with the row held fixed is uniform on its full target exactly when its restriction to $\ker L$ is onto. Otherwise some nonzero scalar functional of its outputs pulls back into the row space of $L$. This follows by extending linear functionals on the image of $L$.

When the target is onto, a change of its value is achieved by translation in $\ker L$. [AkitaCarry.localAverage](Local.lean) proves the finite summation identity for weights vanishing off the good observations. To bound the probability of rank failure, encode the observations on the bad set by a small number of pivot coordinates. If the code has $P$ values and the largest observation fiber has $m$ points, there are at most $Pm$ bad inputs. [AkitaCarry.pivotBudget](Local.lean) proves this step. These arguments run on the original setup law separately for each target. A union bound over their failure events needs no simultaneous observation order.

For $d=128,2048$, $R_d=\mathbb F_q[X]/(X^d+1)$ splits into two fields of degree $d/2$ via $X^{d/2}=\pm i$ with $i^2=-1$. The order of $q$ modulo $2d$ is $d/2$, so the primitive $2d$th roots have that orbit size. One component reads each pair $(a,b)$ as $a\pm ib$. A pair mapping to zero satisfies $a^2+b^2=0\bmod q$. This implies both are zero for the short coefficient ranges and their differences here. Thus every nonzero short polynomial is a unit, and even one component identifies a whole short polynomial. Scalar duals can be represented by any nondegenerate field pairing on each component. In particular, multiplication by a unit has full scalar rank. A nonzero dual on only one factor has multiplication rank $d/2$ and its nonzero coefficient positions occur in opposite pairs spaced $d/2$ apart.

## From T0 to T1 for every fixed root

Regroup the tape into $R_{2048}$ entries. T0 equals $MU$, where the 1,024 rows of $M$ consist of the fixed root's 2,560 short digit polynomials per block. Each nonzero row has a unit entry, so its individual output is uniform. Rows may be identical or otherwise dependent. T1 for one S1 block is the inner product of the first 256 setup entries with that block.

S1 holds 16,768 degree-2048 entries of Z0 and E0 digits, then $1024\cdot11$ entries from T0. An individual T0 image yields eight native groups of 256 scalars with 11 balanced base-8 planes per group. The planes are concatenated in [this order](../independent/sources/akita-params/src/witness.rs#L305). Rows 0 through 64 contain only fixed data in the one-draw calculation. A zero source has zero image and every other such row has a uniform image. Row 109 contains the nonlinear suffix and will be charged in full. Each of rows 65 through 108 touches at most 25 T0 images, at most two partial.

Expose only those T0 rows. In one component let $r$ be the rank of **these rows of M over all 2,560 columns**. Failure of surjectivity in this component requires the 256-entry source, padded by zeros, to lie in their row space. Such a source is determined by at most $r$ pivot entries of that component. The short coefficient property gives at most $8^{2048r}$ possible physical patterns.

If any complete T0 image in the row is active, the observed complete images together carry at least $1024\max(2,r-2)$ uniform scalar dimensions. One active row alone has 2,048. Deleting at most two partial rows loses at most two component dimensions. The complete images can all be decoded from the physical pattern. Each specified pattern therefore has probability at most $q^{-1024\max(2,r-2)}$. The base-two exponent margin against $8^{2048r}$ is at least 40,960 before the small $2^{32}/q$ adjustment. The rank of M outside this particular row's inputs never enters the count.

If only partial images are active, let $h$ denote the number of degree-2048 entries supplied by one such image. They contain $8h$ complete native digit planes touching at most $h$ native groups. For a uniform group of 256 field scalars, comparison with independent 11-digit strings costs at most $(2^{33}/q)^{256}$ by injectivity. The probability of any specified partial pattern is therefore at most $2^{-5888h}(2^{32}/q)^{256h}$. For $h\ge3$ this beats the count for $r\le2$. For $h=2,r=1$ it also suffices. For $r=2$ with both pieces of lengths at most two, both must be active and their lengths sum to at least three by the [layout check](bounds.py). Their observed native groups are jointly uniform. In the rank-two component the two output polynomials are independent uniform field elements over the degree-1024 extension. Fix the opposite component. Each piece touches at most the first two or the last two 256-scalar groups of its own polynomial, so its coordinates lie within one half and are independent uniform scalars. The same count applies with $h$ replaced by the sum. If all observed T0 rows are zero, the source is fixed. All ordinary rank exceptions together cost less than $2^{-5000}$ per row, including both component choices.

### A single active boundary entry

Eight row indices can have just one active T0 entry of length one and no other active images. These are all interior T0-only rows. The single polynomial $s$ consists of eight planes of one 256-scalar group $x$. Expose just $x$, a uniform rank-256 linear observation of U. Fix any nonzero output scalar functional supported on at most 128 of the 2,048 output coefficients. If it is constant on the remaining setup fiber, its pullback on the occupied setup slot belongs to the projection of a fixed space of dimension at most 256. The map from $s$ to that pullback has rank 2,048 for a unit dual or 1,024 for a single-factor dual. For a unit dual at least 1,792 independent scalar conditions hold on $s$, costing a factor $8^{-1792}$ in the independent digit reference. For a single-factor dual use the stronger component argument. Identify the dual of that field with the field by the trace pairing and undo the nonzero multiplier. The possible projections of $s$ then lie in a scalar subspace of dimension at most 256. At most 256 scalar pivots determine the projection. Each reads a pair $a\pm ib$ of balanced base-8 digits, so it has at most 64 possible values. Shortness makes the projection injective on $s$. This gives at most $64^{256}$ patterns out of $8^{2048}$, a fraction $8^{-1536}$. Using just 768 scalar conditions would be insufficient for the union bound.

For single-factor duals each nonzero pair is determined by one coefficient. There are at most 64 such pairs. By padding supports up to the given sizes and taking a union bound, the failure mass is at most
$$
 (2^{33}/q)^{256}\left[\binom{2048}{128}q^{128}8^{-1792}
 +2\binom{1024}{64}q^{64}8^{-1536}\right]<2^{-338}.
$$
Outside this event, every subset of at most 128 output coordinates is jointly uniform **conditional on x**. Full-vector independence is unnecessary. This case is why exposing the whole polynomial instead of the 256 relevant scalars can give the wrong conclusion.

[Energy estimates and T2 propagation](next.md) continue the proof.
