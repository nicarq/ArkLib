# Nonce selection and the two-fold energy bound

**Historical calculations.** The earlier model encoded the root response with radix 128. The schedule uses radix 8. See the [correction and revised scope](../reference/README.md#correction-to-the-root-response) and [seven recomputed cases](../reference/recheck.tsv). Other affected numerical examples in this archive require separate verification.

[Lean theorem](Integrated.lean#L85) · [Numerical inputs](prices.jsonl) · [Observation model](../aligned/projection.md) · [Reproduction](#reproduction)

For the [aligned root](../moving/controls/aligned.root), the common conditional lower bound rises from [99.9878%](../aligned/argument.md) to **99.9893%**. The event requires full rank for both B2 outputs and the 88 live A3 images, plus success in both L3 and L4 nonce searches. The zero row stays in the encoding. The [30-variable fp32 dense profile](../refs/schedule-catalog.tsv#L94) stays at **73,231 bytes**. All changes are in the analysis.

This is a lower bound over the remaining coins **inside a qualifying class of early observations**. We have no bound on how often the classes occur. The six setups below use the same 56 aligned positive digits on blocks 800–805. They demonstrate that the numerical conditions are attainable. Counting how many passed would give no estimate of protocol completeness.

## What changed

| Setup | L3 bound with tilt 3 | L3 bound with tilt 40 | Fits the fixed limits | Joint bound using case values |
|---|---:|---:|:---:|---:|
| Original | 2.9% | 1.8% | Yes | 99.9901% |
| 1 | 2.9% | 1.8% | Yes | 99.9901% |
| 2 | 2.9% | 1.8% | Yes | 99.9900% |
| 3 | 3.0% | 1.9% | Yes | 99.9899% |
| 4 | 2.9% | 1.8% | Yes | 99.9901% |
| Held out | 2.9% | 1.8% | No | 99.9896% |

The percentages in the two L3 columns bound **one proposal's rejection probability outside an explicit exceptional set**. All joint estimates use 1.9% and include the exceptional mass. The last column uses the numerical calculation with less rounding than the common Lean theorem.

The original [search](../aligned/energy.py#L65) initialized its lower endpoint to 100 per thousand. It returned 10.1% on the first five cases, and the previous analysis allowed 12%. Those were conservative choices. Repeating the calculation from zero gives the first numeric column. The second column changes only the exponential parameter. We also changed the low-plane tilt from 1.6 to 1.7 and the analysis margin from 430,000 to 470,000. These choices came from the first five cases. They leave rejection rules and retry counts unchanged.

### What the sixth setup tested

For each position, subtract the artificial mean energy of the fresh vectors and include the F allowance as in the [histogram calculation](../selectors/energy.md#the-probability-of-selecting-a-proposal). Group the resulting fixed contributions by the number of fresh vectors. The groups for zero through four vectors have sizes 16, 80, 152, 128 and 136.

[The limits](limits.json) take the maximum sorted contribution at each rank across the first five cases, rounded up to a multiple of 64. The [checker](envelope.py) verifies a single exponential-moment product using these upper values. A new case can reuse the calculation when its sorted contributions fit within each group, the matching is fixed before the fresh digits are revealed, and the same reference law applies. Use the clipping point of the upper column for both columns. A smaller fixed term then only decreases the energy. [The Lean comparison](Profile.lean) uses monotonicity, allowing dependence among the actual energies.

We fixed the limits before deriving one more seed as the SHA-256 digest of a [separate label and the exact file bytes](holdout.py). The [sixth case](holdout.json) exceeded 5, 41, 18, 14 and 18 limits in the five groups. The resulting **96 misses** show that the fixed limits do not follow from the placement. We left the limits unchanged. The [direct calculation](prices.py) with the actual columns still passed. Its raw variance bound of 78,306,917,124,269 also exceeded the previous limit of 75,000,000,000,000. The mean bound of 780,924,968 leaves room to absorb the increase. The combined budget below was generalized **after** seeing this outcome. The held-out check applies to the previously fixed limits. The generalized budget still needs independent tests.

## What Lean proves

[AkitaInputs.fromColumnTables](Integrated.lean#L85) proves the common bound from the following inputs.

1. **Input energy.** Work under the finite reference law for the fresh squared energies. They are independent in this law conditional on the fixed observations. Give each of the 512 positions a deterministic limit, a monotone rejection price, an overflow probability at most $2^{-42}$ and an upper table for its exponential moment. Extend the sequence beyond position 511 by deterministic zeros. The table product must be at most $\exp(40\cdot512\cdot0.019-20)$. [Staircase](Staircase.lean) integrates positive increments against upper tails. [FiniteInput](FiniteInput.lean) and [Price](Price.lean) turn the caps into a tail bound. The more general price process accepts conditional moment bounds if the reference variables are dependent.
2. **Shared nonce.** Every rejected attempt must violate at least one column condition. Each column has to satisfy the [per-position estimate](../joint/admission.md) below its clipping threshold. [sharedNonce](Integrated.lean#L66) takes one probability mass function for the whole challenge. A union bound handles arbitrary overlap between the 512 rejection events. The reference mass where one-attempt rejection exceeds 1.9% is at most $512/2^{42}+\exp(-20)$.
3. **First success.** For a fixed input the 4,096 draws must be independent with the same proposal law. [FirstSuccess](FirstSuccess.lean) computes the mass of every accepted outcome and of exhausting the budget. With a reference density at most $1.001$, a nonnegative one-draw contribution increases by at most $1001/981$ on retained inputs. Rejected mass is carried separately. We never divide by the overall probability of success.
4. **Last endpoint.** The raw excess must be determined before the partial opening. The residual of the partial opening must have conditional mean zero at this time and second moment at most 161,513,356. [Endpoint](Endpoint.lean) cancels the mixed term and applies the square bound. The result needs a comparison of the actual raw excess squared to the selected reference score, plus the supplied energy decomposition and failure-event coverage.
5. **Remaining costs.** Supply a one-draw plane exception at most $292/10^8$, a raw second-moment allowance $v$, and a trace upper bound $h$. The L4 search needs the [filtered retry hypotheses](../fullrank/retries.md) for its three parts per million allowance. The other rank and affine errors have a separate allowance of $1/200000000$. The Lean theorem also charges L3 exhaustion and the exceptional set.

For $c=12/(11\cdot1024)$ the [combined energy test](Admission.lean#L75) accepts any positive $g$ satisfying

$$
g+49152+20680794+470000+1267730+ch\le24900000,\qquad
c^2(1001/981)v+161513356\le10^{-4}g^2.
$$

Lean checks the original rounded values with $g=1580000$ and the sixth case with $g=1600372$. The joint energy event costs at most 100 parts per million. The plane, L4 and remaining costs add at most 3, 3 and 1 respectively, leaving $1-107/10^6$.

**Boundary of the verification.** The Lean files check the implications. The [setup projection and rank argument](../aligned/projection.md), actual single-proposal price table, distribution comparison, selected-score domination, endpoint centering for this protocol, one-draw moment estimates and L4 hypotheses still require external mathematics or numerical checks. Lean does not ingest the six solver outputs. The key open problem for [equation (340)](../refs/akita.txt#L10571) is controlling the conditional law or the cost of failing these premises for arbitrary honest prefixes. The current argument averages over some setup randomness inside the observation class.

## How the external results enter

The [pinned revisions and file digests](../aligned/fragments/sources.tsv) identify the external code. The checker stages just five verified source files in a temporary directory. It leaves the ArkLib dependency graph unchanged.

| Source | Use and scope |
|---|---|
| [OpenAI conditional MGF step](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Combinatorics/BalancedRyser/Probability/ConditionalMGFStep.lean#L34) | Imported in the main proof. Each conditional exponential cap contributes one product factor. |
| [OpenAI sampling without replacement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/Combinatorics/BalancedRyser/Probability/WithoutReplacementCoupling.lean#L304) | [ColexSupport](ColexSupport.lean) places the initial $2^{98}$ size-31 supports in the first 127 positions and bounds variance by $36.14c^2$ when one replacement changes a score by at most $c$. This applies to the uniform input prefix before selection. The existing sign calculation still uses the sharper pair counts. |
| [DeepMind finite Doob–Freedman](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/Concentration/FiniteDoobFreedman.lean#L382) | [ColumnTail](ColumnTail.lean) proves a fallback threshold of 5.4% with tail at most $\exp(-20)$, from independent capped column prices in $[0,0.43]$, total mean at most 8.5 and sum of second moments at most 0.4. The six individual inputs pass. The shared limits use the full exponential calculation. |
| [DeepMind finite probabilistic method](https://github.com/google-deepmind/formal-conjectures/blob/6537f5643b8b94e62f8688947a98c5509bf5a458/FormalConjecturesForMathlib/Probability/FiniteMethod.lean#L82) | [existsInSlice](Integrated.lean#L134) finds a passing tape in any slice larger than 107 parts per million of a uniform finite space with a corresponding total failure-count bound. It gives no per-slice probability guarantee. |
| [Anthropic retry analysis](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/Prob/Sampling/Retry.lean#L29-L47) | The first-hit idea motivated the local PMF proof. The external QL library is outside the build. |
| [kzoacn project inventory](https://github.com/kzoacn/math/tree/2497f9b3a12b89fcedf0568245486fd770fc0ed3/lean) | No matching standalone probability lemma was identified in the reviewed inventory. |

## Reproduction

Use Lean 4.36.0 with the fork's built Mathlib packages, Python 3.10 or later and a C++17 compiler supporting 128-bit integers. From the fork root run

~~~sh
cd research/akita-completeness/integrated
bash replay.sh --fetch
bash replay.sh --fetch --full
~~~

The second command includes the first and also regenerates all six setup and score records. Offline, set AKITA_SOURCE_CACHE to a directory containing the pinned source files under their owner_repo paths and omit --fetch. MATHLIB_PACKAGES and LEAN_EXE can override the defaults. The [build](build.sh) treats Lean warnings as errors. The [audit](audit.py) checks all 42 local theorems for nonstandard axioms. The [declaration report](axioms.log) records each result. [Tests](tests.py) sum the histogram masses directly with 85-digit decimal arithmetic, compare each threshold and joint bound with the rational calculation, and exercise shared challenges, first success, bad inputs and the holdout.

The [numerical check](prices.py) rounds each exponential upward on a $2^{-96}$ grid and rounds the right side downward. Its [exponential recurrence](../aligned/energy.py#L16) uses 192 terms. For arguments at most 40 the remaining term ratio is at most $40/193$, so one additional copy of the last term covers the remainder. The [older histogram tests](../aligned/tests.py) separately verify the tail tables against exact integer counts.
