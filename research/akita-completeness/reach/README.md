# Weighting Akita retry costs by the histories that reach them

**Historical calculations.** The earlier model encoded the root response with radix 128. The schedule uses radix 8. See the [correction and revised scope](../reference/README.md#correction-to-the-root-response) and [seven recomputed cases](../reference/recheck.tsv). Other affected numerical examples in this archive require separate verification.

[Progress assessment](progress.md) · [Two-level theorem](Average.lean#L63) · [Reach calculation](Reach.lean#L47) · [Six inputs](six.tsv) · [Paired sign test](signed.tsv)

Under the conditions below, the common bound for failure of the live rank tests or either L3/L4 search improves from [107](../integrated/README.md) to **95 parts per million**. This gives at least **99.9905% conditional success** at the same [73,231-byte profile](../refs/schedule-catalog.tsv#L94). The rank tests concern the two B2 outputs and 88 live A3 images. The structural zero row stays in the proof. All constants below are analysis choices. No field, retry count, setup distribution or protocol step changed.

The calculation is inside classes of early observations where the hypotheses hold. The mass outside those classes is unknown. No numerical bound here applies to the entire protocol or to every honest request.

## The target

For each admitted honest request and each response level, [Theorem 10.9, equation (154)](../refs/akita.txt#L4526) uses

$$
  \xi_h \;\ge\; \mathbb E[{\bf 1}_{\mathrm{Reach}_h}\,q_h(\tau)^{N_h}].
$$

Here $q_h$ is the probability that one fresh attempt fails given the actual history. Take the power at a fixed history before averaging. A single history with poor admission can contribute little when it is rare. An average one-shot failure probability raised to the retry count can underestimate the true cost by orders of magnitude.

[Equation (340)](../refs/akita.txt#L10568) asks for a stronger per-response guarantee at every reachable prior transcript. In an [earlier ideal-model example](../independent/README.md), even conditional on sampling the challenges, one specified L4 history has admission at most 1.8318% against a 2.5% benchmark. That example uses the support of an ideal tape. There is no corresponding concrete hash seed or serialized proof. The result is specific to these model assumptions and this benchmark.

[exhaustionIdentity](Reach.lean#L17) gives the reached cost for repeated independent proposals conditional on the history. [reachCost](Reach.lean#L47) handles a partition by earlier observations. For a reached event $R$, omitted classes $M$, covered-class upper bound $b$ and comparison allowance $e$, the total cost is at most

$$
 \Pr[R\cap M] + b\,\Pr[R\setminus M]+ e.
$$

Each covered class must supply a bound on its **reached contribution** scaled by its reached mass. For the two-level application, use the pre-L3 class and include subsequent failure in the loss. A test performed after seeing the selected nonce can change the distribution. An unconditioned class average alone need not survive such a test. The bad-class term above is still unpaid for arbitrary roots.

## Changes to the proof

### 1. Charge the actual L4 retry probability

[exponentialToSquare](Quadratic.lean#L18) uses the [earlier fixed-input bound](../fullrank/Envelope.lean#L64). At energy $E$, assume the per-attempt failure probability $p$ is between zero and one and satisfies the affine bound of [the filtered L4 analysis](../fullrank/retries.md) when $E\le 24{,}980{,}000$. The original covariance, sampling, symmetry and pool assumptions still apply. For $d\ge1{,}600{,}000$ and $E-24{,}980{,}000\le x-d$, Lean proves

$$
 p^{4096}\le 2^{-100}+(x/d)^2 .
$$

For $x\le d/2$ the exponential bound is at most $\exp(-100)$. For $x\ge d$ the square is at least one. In between, $x(163/2{,}000{,}000)\ge1$ implies $d\le x\exp(163(d-x)/2{,}000{,}000)$. Squaring the rearranged inequality completes the middle case. This recovers 80,000 units of energy margin and absorbs the earlier separate retry charge.

At the last opening, let $P$ be its energy, $Z$ the earlier state and $R$ the positive excess of raw energy above its baseline. Use $x=P-\mathbb E[P\mid Z]+cR$, $c=12/(11\cdot1024)$. The law of $P$ may vary with $Z$. [averageOpening](Quadratic.lean#L50) uses [DeepMind's shifted second-moment identity](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/Concentration/Cantelli.lean#L91) at each state. The mixed term vanishes. [endgame](Average.lean#L41) requires a conditional mean bound of 1,267,730 and an **average** conditional variance bound of 161,513,356. A proof for the actual opening law is still required.

Given trace bound $h$, one-proposal second-moment allowance $v$, and $\mathbb E R^2\le (1001/981)v$, choose $d$ with

$$
 d + 49152 + 20680794 + 470000 + 1267730 + ch \le 24980000.
$$

The corresponding L4 contribution is at most $2^{-100}+(161513356+c^2(1001/981)v)/d^2$. The [budget checks](Average.lean#L14) reserve four additional parts per million for the earlier plane, rank, affine, histogram and exhaustion errors.

| Trace limit | Second-moment limit | Distance | L4 ppm | Total ppm |
|---:|---:|---:|---:|---:|
| 800,000,000 | 75,000,000,000,000 | 1,660,000 | 91 | 95 |
| 785,000,000 | 80,000,000,000,000 | 1,676,000 | 91 | 95 |
| 800,000,000 | 80,000,000,000,000 | 1,660,000 | 93 | 97 |

The 95 ppm statement uses either of the first two rows. The wider third row trades two ppm for simultaneous relaxation of both limits. The first six cases informed the choices. All six fit the second row. Their individual arithmetic checks use less rounding.

### 2. Keep the distribution through setup reuse and packing

[retainedLaw](Retained.lean#L41) takes the lift and correction hypotheses of [the aligned proof](../aligned/Aligned.lean#L13). For a nonempty observation class, translations that preserve all observations and shift the retained output by any desired amount give equal fiber sizes. [OpenAI's finite-law result](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Combinatorics/Ryser/Probability/Product.lean#L127) then gives the exact uniform output law. [freshCoordinates](Retained.lean#L71) uses its product formulas to produce Mathlib independence for coordinates of a uniform Cartesian product. [finiteColumnProcess](Retained.lean#L112) needs independence only for the finite list of columns.

Packed digits from a uniform field word need a further step. For an injective packing from $q^n$ states into $(2^{32})^n$ possibilities, [exactChange](Packing.lean#L16) puts weight zero off the encoding image and constant density on it. [fieldRatio](Packing.lean#L37) proves that density at most 1.001 for $q=2^{32}-99$ and $n\le21760$. [selectedTransport](Reach.lean#L107) applies it to the unnormalized first-success score with exceptional inputs removed. Independence applies to the reference product. The actual packed digits can be correlated. A concrete application must prove that the chosen observations preserve the claimed law, the packing is injective and the selected score represents the experiment.

### 3. Bound the cost of changing proposal distributions

[Anthropic's finite-retry comparison](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Prob/Sampling/Retry.lean#L56) motivated a local proof with time-dependent kernels. We imported no QL code. [weightedComparison](Selection.lean#L66) compares two sequences of one-step laws on failure or an accepted value. A common continuation score lies in $[0,1]$, terminal values agree and the reference rejection probability is at most $r<1$ on the retained inputs. At **each** attempt index, the weighted average of the positive mass discrepancies must be at most $\epsilon$. These discrepancies equal total variation for finite probability laws. The recursion charges at most $\epsilon/(1-r)$.

[retainedCost](Reach.lean#L86) specializes this to $r=0.019$, giving $1000\epsilon/981$. This is a comparison theorem, separate from the 95 ppm calculation. The discrepancy must still be estimated for the actual histories. The comparison does not permit replacing later conditional laws by their unconditional marginals. If continuation depends on past information, include it in the represented state and verify the recursion.

## Paired sign experiment

After freezing [the budgets](Average.lean) we kept the original fixture, masks, opening points and all 56 support positions. We changed the sign at block $b$ and slot $k$ to $(-1)^{b+k}$, giving 28 positive and 28 negative digits. [The test](probe.py) generates a private copy of the earlier solver with only the input guard specialized to this pattern. The previous all-positive control is unchanged.

The [solver](signed.log) retained 164 images with 16 uncovered positions. A [separate replay](signed-lifts.log) checked 17 targets in each of three rows, verified the 768 fixed classes and changed one T2 coordinate in each row while matching the earlier observations. The [signed calculation](signed.tsv) gives trace 777,646,160, second moment 68,343,917,697,788 and a 1.8% rejection ceiling outside the exceptional set. It passes all three budget rows. Its case-specific conditional calculation gives 99.9911%. This paired example is neither an independent new setup nor a random sample of possible witnesses.

## Source review and replay

[Five revision records](copies.tsv) identify complete Git path inventories and the Lean files selected for local search. All selected checkouts live in ignored scratch space. Only formal-conjectures advanced since the earlier survey. The finite averaging lemma is unchanged by SHA-256. The kzoacn index and project description did not yield a standalone probability module for this problem. The full path counts are not counts of files read. [Eight source pins](sources.tsv) are compiled unmodified, including three additions to the earlier five.

Use Lean 4.36.0, the fork's populated Lake package directory, Python 3.11 or later, and a little-endian C++17 toolchain with 128-bit integers. From the fork root run

~~~sh
cd research/akita-completeness/reach
bash replay.sh --fetch
bash paired.sh
~~~

For offline use set AKITA_SOURCE_CACHE to the directory of sparse checkouts named owner_repo and omit --fetch. The [axiom report](axioms.log) covers the 29 new theorems. The first command verifies pinned source hashes, compiles the original and new proofs, recomputes the six records and the sign check, and runs the earlier and new tests. The second regenerates the signed input and checks the three setup corrections. Earlier setup regeneration is available through [the original replay](../integrated/README.md#reproduction). The research directory stays outside the production imports. Full protocol correspondence and independent mathematical review remain open.
