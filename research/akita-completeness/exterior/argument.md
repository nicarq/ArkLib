# Bounding rejection when the rest of the witness depends on the setup

## Experiment

Use the direct, single-group, single-chunk [30-variable schedule](../witness/input/fp32_dense.aks) without setup offloading. Use a fixed full-field root and ordinary opening query independent of setup and prover coins, including the zero and rank-deficient cases. Reserve independent ideal draws at fresh labels as in the [carry experiment](../carry/argument.md). Use the deployed address reuse pattern. Every repeated address reads the same word. Bound a joint event on reaching L3, with no conditioning on a transcript or a successful prefix. The final transfer allows up to $2^{23}$ independent setup words within total variation $q/2^{64}$ per word of uniform for $q=2^{32}-99$. It makes no claim about a deterministic seed.

First work with a uniform tape and one pre-sampled draw at L0 through L2. Each level uses the unfiltered coefficient-only sampler. The [early selection calculation](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) bounds the change in mass on the passing values by 1.009 for the three stages together. This uses the geometric sum at each prefix. The capacities are six base-8 response digits at L0 and three base-16 digits at L1 and L2. The root digit basis 128 applies to the input. The [stage check](../reference/model.py) pins these choices. The upper estimates below may drop any additional restriction on reaching a later stage.

## A sharper score for a fixed L3 witness

Write $E_j$ for the sum of the squared coefficients at column $j$ across the twelve degree-128 physical rows, counting zero padding. Let $S=512\cdot10^9$. Define $R=\sum_{j<512} C(E_j)/S$ from [rotation.txt](rotation.txt). Round energy up to the next listed value. Beyond the last entry use $S$. A term of $S$ alone makes the bound trivial. Otherwise use the union bound over all scalar outputs. In both cases $p\le\min(1,R)$.

Here is why the table works. For one column and one output coefficient, the [signed comparison](../joint/admission.md) has 372 terms, with magnitude at most 16. The first excluded coefficients are 496 and $-529$. At $(T,h)=(496,430),(529,466)$ use $(z-h)_+^3/(T-h)^3$, with a sign reversal for the second tail. For clarity, the comparison has three steps.

1. Average over the sign of each selected coefficient. Convexity in squared magnitude bounds the result by activation at magnitude 16 with probability $x^2/256$ for physical coefficient $x$, and zero otherwise.
2. For $m$ active terms let $H(m)$ be the hinge expectation with independent signs. Its first and second differences are nonnegative. This follows from the centered second and fourth differences of the cubic hinge. [The finite check](verify.py) also verifies the two differences by integer binomial sums for every used $m$. On a colex cylinder, average the optional activations at fixed sum within a row. Then average the resulting 372 Bernoulli parameters, including the forced positions. Each step increases or preserves the expectation by the [pair inequality](../joint/Joint.lean). Iteration follows by choosing a maximizer of smallest squared norm at fixed sum.
3. The resulting sum $f(p)$ of two binomial expectations is increasing and convex on $[0,1]$. For each Bernstein polynomial of degree $N=372$, differentiation gives $N$ times the polynomial of degree $N-1$ of first differences. Differentiating again gives $N(N-1)$ times the degree $N-2$ polynomial of second differences.

Condition on a cylinder in each of the 12 independent row masks. One cylinder fixes $31-k$ positions and chooses $k$ uniformly among the first $n$. Write $A,B,C_0$ for the sums of activation probabilities in forced, optional and unused positions for this rotation. Put $e=256(A+B+C_0)$. The row contributes $A+kB/n$ to $Np_r$, where $r$ is the output rotation. The upper and lower corrections are

$$
d_+ =95(31-k)+\max(0,126k-31n),\qquad
d_- =31(128-n)+\max(0,31n-126k).
$$

Since $A\le31-k,\ B\le n,\ C_0\le128-n$, [correction](Rotation.lean) gives

$$
31e/256-d_- \le 126(A+kB/n)\le 31e/256+d_+.
$$

Sum over rows and divide by $126N$. Round the endpoints outward to the $1/4096$ grid and use zero if the left endpoint is negative. The new information is the **exact rotation mean**. At each mask position the input positions run through a permutation of the 128 coefficients. Negacyclic signs disappear on squaring. Thus, conditional on these very same cylinders,

$$
\bar p=\frac1{128}\sum_{r<128}p_r = \frac{31 E_j}{128\cdot256N}.
$$

[rotationMean and chordSum](Rotation.lean) justify bounding the mean of $f(p_r)$ by the chord between the two endpoints evaluated at $\bar p$. For coincident endpoints use their value. This preserves the law of one reused mask. No independence across output coefficients or columns is needed.

[rotation.py](rotation.py) convolves the paired corrections with masses $\binom nk/2^{98}$, charging discarded mass above a total positive correction of 2,100 at probability one. Every retained endpoint is in the grid and each hinge value is below one before the ceiling could clip it. The code asserts this by checking that even its clipped, upward-rounded value is strictly below one. Round each hinge and chord up to a multiple of $2^{-100}$. Multiply the averaged scalar price by $128\cdot512\cdot10^9$ and round up.

A grid entry at energy $e'$ bounds every $e\le e'$ by increasing some of the activations in $[0,1]$ until total energy reaches $e'$. There is room since $e'\le100000<12\cdot128\cdot256$. This only increases the scalar comparison. It justifies both rounding up at step 125 and taking suffix minima of the valid upper bounds. No larger physical witness has to exist. For 512 identical energy limits of 46,000 the upper score decreases from 0.960636446 to 0.760181234.

## Which images are covered?

The unconditional argument uses the [local packed-row proof](../carry/next.md). Freeze the earlier independent coins in the one-draw experiment. Work separately with each block $b$ of ten T2 polynomials.

* **All roots.** Take $b=12,13,16,\ldots,22$. The first two use E1 partials of fixed S1 inputs. The other seven are built from halves and whole T1 images of fixed S1 inputs. Each source is fixed or determines linear observations $z=LU$ of the shared tape with scalar rank $d\ge1024$. Only the needed observations are fixed. S1 contains 15,360 fixed Z0 slots and 1,408 E0 slots, consistent with the corrected response radix.
* **Additional root check.** Write $M$ for the $1024$ by $2560$ root digit matrix over $R_{2048}$. If its last 1,920 columns span its full image in both CRT components, take blocks $0$–$5$, $10$–$14$ and $16$–$28$. T0 then reveals no information about the first 640 setup entries, because the tail absorbs every prefix translation. Freeze T0 before the local proof. The extra Z1 blocks avoid the nonlinear suffix, E1 block 14 is fixed, and the T1 inputs used through block 28 are fixed. Extend any locally overflowing response by a fixed default off the passing event. See the [slot calculation](../carry/blocks.py).

In either case a fixed zero source yields zero, and a fixed nonzero short source gives a uniform ten-image block. For positive $d$, on a fiber of $L$ with a surjective output map, translation in its kernel gives the uniform ten-image law. If surjectivity fails, restrict a nonzero annihilating functional to one of ten rows and one of two CRT components. Divide out its nonzero field multiplier. The projected source then lies in a fixed scalar space of dimension at most $d$. At most $d$ pivot pairs of physical coefficients from $[-16,16]$ determine the whole projection. Shortness recovers the source from the projection, and invertible packing and digit recomposition recover $z$. Counting the multiplier choices bounds the exceptional mass per block by

$$
20q^{64}(33^2/q)^d < 2^{-19450}.
$$

This is the [carry counting argument](../carry/argument.md#local-linear-observations) under its stated field, layout and rank hypotheses. The law applies **within one block**. It is never asserted after conditioning on the other blocks, the residual or the entire transcript.

For the three full-length [replay roots](../reference/profiles.cpp), the five digit columns repeat 512 times, so the tail contains every column type. For the six-row scattered root a unique tail column certifies each live row. One live row of the 56-row scattered root has no tail support. The remaining six examples have only early columns. [profiles.py](profiles.py) checks the scattered patterns and uses the stronger hypothesis only for the four indicated roots.

## Charging the unobserved images

For output $a<10$ of block $b$, plane $d<8$ is in slot $3312+80b+8a+d$, at column modulo 512. Let $n_j$ count covered cells in the column. For the unrestricted calculation 304 columns have one and 208 have two. Under the rank test 128 have three and 384 have four. Each block contributes to 80 different columns.

Let $c_j$ charge the actual energy of every other cell, replacing **all** 192 binary cells in slots 5712 through 5903 by 224 apiece. This suffices by [the packing identity](../reference/Reference.lean) for the two compressed outputs and their reduced products. Thus $c_j$ uses no B2 or D2 output. In the empty padding charge zero. The covered cells have individual energies $X_i$. A uniform block of 1,280 field scalars injects into 10,240 balanced base-16 digits. Comparing to independent digits costs a density factor $\rho=(2^{32}/q)^{1280}\le q/(q-99\cdot1280)$ **once per block**. In this comparison law the 80 disjoint cells are independent. Each energy has probability generating function

$$
16^{-128}\left(\sum_{v=-8}^7 z^{v^2}\right)^{32}
\left(\sum_{v=-8}^7 z^{2v^2}\right)^{96}.
$$

The mean is $\mu=4816$. [prices.py](../reference/prices.py) computes the integer CDF by coefficient recurrence. [verify.py](verify.py) checks every coefficient independently by multiplying the two polynomials at $z=2^{528}$, larger than the entire count $2^{512}$.

Put $t=1$ for the first 80 columns and $t=0$ elsewhere. For each plan use positive constants $(a_t,b_t)$ and a cutoff $D$ from the table. The first 80 columns have both E2 cells and five T2 cells. The constants are free analytic parameters held fixed for all witnesses.

| Scope | $(a_0,b_0)$ | $(a_1,b_1)$ | $D$ | $k$ |
|---|---|---|---:|---:|
| All roots | 105000, 60 | 260000, 120 | 6910 | 190 |
| Tail check | 113000, 130 | 269000, 250 | 3320 | 42 |

For $z_t=a_t/(2b_t)$ use the increasing convex function

$$
H_t(d)=b_t\big(\max(0,d+z_t)^2-z_t^2\big).
$$

For each $j$ with its $t$ and $n=n_j$, define the integer upper envelope
$$
G_j(c)=\max_{y=0,\ldots,n(\mu+D)}
 \left\{C(c+y)-\left\lfloor n H_t(y/n-\mu)\right\rfloor\right\},
\qquad G=S^{-1}\sum_j G_j(c_j).
$$

It suffices to visit $y=0$ and the starts of the price intervals because $H_t$ is nondecreasing. Repeated earlier intervals evaluated at zero cannot increase the maximum. The floor applies also to negative values. [cost.py](cost.py) performs exact integer division. The test compares against direct enumeration for energies on both sides of discontinuities and beyond saturation.

Suppose every covered cell satisfies $X_i-\mu\le D$. The column bound follows with $y=\sum X_i$ by convexity,

$$
 C(E_j)\le C(c_j+y) \le G_j(c_j)+\sum_{i\text{ at } j} H_t(X_i-\mu).
$$

This is pointwise. In particular one may choose every residual cell **after seeing** the covered images. [columnBound and regroup](Residual.lean) verify the supporting-line inequality and summation by blocks. Thus $R>G+\delta$ requires a cutoff violation or at least one block exceeding a threshold $J_b$ with $\sum_b J_b\le S\delta$. A fixed zero block has only negative penalties and never contributes such an event. Neither $G$ nor the success indicator appears in the block event.

## How often does the score exceed the residual?

Use the independent digit comparison within a block. Write $w$ for the number of its cells of type 1. With $\theta>0$, define
$$
 A_t(\theta)=\mathbb E\left[{\bf1}_{X-\mu\le D}\exp(\theta H_t(X-\mu)/10^9)\right].
$$

The passing-cutoff contribution to the event $\sum_i H_{t_i}(X_i-\mu)>J_b$ is at most
$$
 \exp(-\theta J_b/10^9) A_0(\theta)^{80-w} A_1(\theta)^w.
$$

The indicator stays inside the expectation. There is no division by its probability. [truncatedTail](Tail.lean) checks the inequality from the moment bound. For each $w$ in [cost.tsv](cost.tsv), [cost.py](cost.py) chooses the least integer $J_b$ passing the outward-rounded comparison with $2^{-k}$. The positive tilts are fixed by $w$ alone. For signed arguments $|x|<m=2^{20}$ use $(1+x/m)^m\le e^x\le(1-x/m)^{-m}$, rounding on a $2^{-160}$ grid at the start and after each squaring. The left side bounds the denominator from below and the right side bounds each numerator term from above.

For $B$ blocks the uniform one-draw exceptional probability is bounded by
$$
 u=B\left[2^{-19450}+\frac{q}{q-99\cdot1280}
 \left(80\Pr_{\rm digits}[X>\mu+D]+2^{-k}\right)\right].
$$

The two total threshold charges $\sum_b J_b/S$ are at most 0.218808 and 0.368146. The respective values of $u$ are below $2^{-186}$ and $2^{-36}$. These are upper bounds by addition of marginal event probabilities. A product of their probabilities would be unjustified.

For the independent ideal setup law let $1+V$ denote a one-word likelihood ratio relative to uniform. Then $\mathbb EV=0$, $|V|\le1$ and $\mathbb EV^2\le\mathbb E|V|<2^{-31}$ by the stated total variation. The [tenth moment calculation](../joint/argument.md) gives $(1+1013\cdot 2^{-31})^{2^{23}}<64$ for the full likelihood ratio. Apply Hölder, then the 1.009 early selection factor. This gives

$$
 \Pr[J\land R>G+\delta] \le 1.009(64u^9)^{1/10}.
$$

For residual cutoff $a$, the joint probability of reaching and exhausting the L3 coefficient search is at most
$$
 \Pr[J\land G>a]+1.009(64u^9)^{1/10}+(a+\delta)^{4096}.
$$

Here $a+\delta$ is 0.960 or 0.993. The 4,096th power uses independent **attempts given the history**, as in [Akita, p. 72](https://eprint.iacr.org/2026/1983.pdf#page=72). The envelope keeps all dependence among responses in an attempt. [exhaustion](Residual.lean) and [residualEvent](Tail.lean) check the probability splits. The script verifies the exact strict comparison after subtracting the retry term from the target and raising both sides to the tenth power. This yields the [reported bounds](README.md). No claim bounds the first term for all inputs yet.

## Nearly constant raw responses

One obstruction is easy to produce at the level of digit bounds. A raw L2 response filled with $-136$ lies in the representable interval. Its three base-16 planes are $(-8,-8,0)$. [Packing](../law/prefix.hpp) gives two cells of energy 14,336 and one of energy zero per ring position. Since $512$ is prime to $3$, the six response rows put four high cells in every column, for $E_j\ge57344$ before any partials or images. Both residual tests fail even with every other actual cell set to zero. [patterns.py](patterns.py) checks this arithmetic. This is a stress case for a relaxed set of inputs. It supplies neither a valid earlier history nor a lower bound on actual rejection.

A separate estimate bounds how often an honest search can select this type of response. Fix **any** reached prefix before drawing the L2 masks. At raw position $j<1024$ with a nonzero source, choose one nonzero short entry $s$ deterministically, then freeze all masks except the one multiplying it. The response in $R_{128}$ is $b+s m$. The [short-unit argument](../carry/argument.md#local-linear-observations) makes multiplication by $s$ injective. The [challenge stream](../refs/stream.rs#L10) at this unfiltered site is uniform on $2^{129}$ distinct masks since $31+\lfloor\log_2\binom{128}{31}\rfloor=129$. Each particular target response has probability at most $2^{-129}$ in one draw. This holds separately for every active position. It gives no independence between positions. A position with entirely zero source is zero deterministically and is excluded from the event.

The passing interval has 4,096 elements. A vector agreeing with an arbitrary constant with at most $t$ exceptional indices has at most
$$
 N_t = 4096\sum_{i=0}^t\binom{128}{i}4095^i
$$
possible values on a passing draw. The probability of selecting **any** such vector in **any** active position, jointly with passing L2, is at most
$$
 \frac{1024 N_t}{2^{129}}\frac{1000}{995}.
$$
The last factor uses the [uniform L2 overflow bound](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) of 0.0047198061 and sums the geometric series at that prefix. This estimate already holds for each fixed setup and earlier history in the fresh-draw model. [injectiveMask, responseCount and filterCost](AlignedTail.lean) check the algebra, counting and ratio steps. [Integer counts](patterns.tsv) give less than $2^{-106}$ for constant vectors, $2^{-70}$ for at most two exceptions and $2^{-35}$ for at most four.

Many different raw vectors can produce the same two low planes. This counting bound does not cover all such choices of high digits. It cannot replace the missing estimate on $G$.

## Papers and choices

The [Graphify record](graph.json) identifies the frozen snapshot, five graph queries, the catalog query, retrieved IDs, checked claim IDs and PDF hashes. Two ideas were useful.

* [Lova, p. 19](https://eprint.iacr.org/2024/1964.pdf#page=19) budgets a tail event for folded witness norms to retain compact parameters. Here the corresponding budget uses the exact packed-cell distribution on one block and a union across blocks. The Bernoulli count from Lova would require a different experiment.
* [Formally Verified Correctness Bounds for Lattice-Based Cryptography, p. 11](https://eprint.iacr.org/2025/1562.pdf#page=11) keeps coefficient-dependent laws in the presence of asymmetric rounding. This motivated keeping the rotations through the averaging step. The identity here uses the actual colex masks. No rounding law or numerical failure rate transfers from that calculation.

The target is the [recursive response discussion in Akita, p. 114](https://eprint.iacr.org/2026/1983.pdf#page=114). The analysis applies to the specified direct schedule and its unfiltered L2 and L3 sites. A filtered site may have dependent signs as discussed on [p. 74](https://eprint.iacr.org/2026/1983.pdf#page=74).
