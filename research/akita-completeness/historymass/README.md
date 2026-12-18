# How often a fixed honest request reaches expensive L3 and L4 inputs

For every admitted root and ordinary query fixed before the shared setup, the **eight inner images of L3 row 9** contribute less than **1,029,572** to L4 input energy except on reached probability below $2^{-64}$. This covers arbitrary ranks and repeated rows. The previous deterministic maximum for those eight images was 2,759,680. There are 96 inner images in total.

For L3, six tests use the actual response, partial openings and compression but can omit the prices of 126 of the 300 T2 images. Each test supplies a lower bound on the pass probability per attempt. The joint probability of reaching L3 and overestimating the pass probability with **any** test is below $2^{-32}$. The weakest floor is 2%, the strongest 60%. We still need to prove how often at least one test applies.

The general completeness claim remains open. The [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) still uses **73,231 bytes**. All arguments are about the distribution of an unchanged prover. There is no change to a witness, message, challenge, acceptance rule, retry limit or setup.

## Experiment

Use the direct 30-variable, one-group route with $q=2^{32}-99$. L0 is the root. A fixed request can have dense, sparse, repeated or deficient rows. Use the [ideal paged setup](../fullrank/review.md#why-the-setup-comparison-is-exact-here), independent draws at distinct fresh labels and identical values at reused addresses. The root response uses [six base-eight digits](../reference/README.md#correction-to-the-root-response). Use [the early first-success comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) through L2. With local passing conditions retained when required, the reached submeasure on selected values and fresh coins costs at most 1.009 times the one-proposal measure. This comparison concerns values, so we do not fix an earlier selected nonce index and assume the same law. The paged setup comparison is exact under this model.

Write $R_i$ for reaching level $i$ before the nonce search, and $H_i$ for reaching that search and exhausting 4,096 attempts there. We bound joint events such as $\Pr[R_3,T_9\ge t]$. We never divide by $\Pr[R_3]$. This is the averaging required for [Theorem 10.9, equation (154)](../refs/akita.txt#L4526). It does not establish the stronger [per-prefix premise](../refs/akita.txt#L10568), or a probability law for a fixed deterministic hash seed.

## Where setup reuse enters

* [Row 9](images.md) follows 64 T2 outputs to the eight T3 images. The same 4,096 small setup entries generate the earlier input and hash the resulting digit vector. We bound the cost of letting that seed choose a subspace by counting short spanning columns separately in each field factor. A second threshold of 1,097,544 has reached probability below $2^{-170}$.
* [L3 pass floors](columns.md) use convexity at each physical column, then Hölder across 23 groups. Each group gets its own exposure. The test does not condition on the remaining entries being independent of those images. [Three reconstructed witnesses](columns.md#three-controls-on-the-actual-layout) pass all six tests. Their common setup tape cannot estimate the frequency of passing.
* [Low response digits](digits.md) control the raw law at covered columns. The reached probability of **any** covered scalar having total variation greater than 0.01 from uniform on 32 residues is below $2.628\cdot10^{-9}$. A separate mean-energy result retains arbitrary offsets from the other masks. Coverage, joint fluctuations and selection still matter.

## What remains

At a reached history $h$ just before L3 attempts, let $p_*(h)$ be the largest passing floor in the [table](columns.md#charging-the-designated-cells-under-the-reached-law), or zero if all tests fail. Let $E_4$ be the total packed L4 input energy. Write $T_9$ for the eight-image energy above, known at the history. Define

* $B=\Pr[R_3,p_*=0]$.
* $x(h)$ is the probability that **one fresh L3 proposal** passes, would reach L4 as the selected candidate, and has $E_4-T_9>24003103$. It retains the other 88 images, both response planes, partial openings, compression and the shared setup. Integrate any further fresh coins conditional on that candidate. If its index matters, take an upper bound valid for every index at this history.
* $X_p=\mathbb E[{\bf1}_{R_3,\ p_*=p} x(h)]$ for each positive floor $p$. Write $X=\sum_p X_p$. Each raw term is a joint mass, with no prior conditioning on a successful draw.

Outside the exceptional events, $T_9\le1030000$ and the actual L3 pass probability is at least the assigned floor. If $p>0$, the cost of exhausting L3 is at most $(49/50)^{4096}<2^{-119}$. For single-attempt failure probability $q_3$, the [first-success formula](../admissionlaw/selection.md#what-to-measure) multiplies $x(h)$ by at most $\sum_{i<4096} q_3^i\le 1/p$. This assumes fresh independent proposals at fixed history and a downstream law independent of rejected attempts given the successful candidate and index. If $E_4>25033103$ and $T_9\le1030000$, the remaining energy exceeds 24,003,103. The [sum](joint.log) of the common rank cost, all six moment costs, the L3 exhaustion ceiling and the eight-image tail is below $2^{-32}$. Thus
$$
 \Pr[H_3\ \lor\ (R_4\land E_4>25033103)]
 \le B+2^{-32}+\sum_{p>0} X_p/p
 \le B+2^{-32}+50X .
$$
For $E_4\le25033103$ use the earlier [fixed-input L4 exhaustion bound](../admissionlaw/orbit.md#retrying-and-integrating) under its filter and sampler hypotheses. We obtain
$$
 \boxed{\Pr[H_3\lor H_4]\le B+2^{-32}+\sum_{p>0} X_p/p +0.000646.}
$$
A raw failure contribution in the strongest tier costs a factor $5/3$, versus 50 in the weakest. As a **sufficient target only**, if $B\le0.004$ and $X\le0.0001$, the right side is below 0.9647%. We have not established either inequality. [Alternative illustrative targets](joint.log) assign all the raw cost to one tier at a time. These results concern two nonce searches. Other stage and protocol losses still need a common budget.

The next two estimates are the distribution of the exterior sum $A_r$ over prior folds and a joint upper tail for the residual energy with passage inside the same integral. Replacing the unproved $B$ and $X_p$ by empirical frequencies or by the single-coordinate digit estimate would leave a gap.

## Verification

Run `bash historymass/replay.sh --local` from the research root. Omit `--local` to include [the preceding chain](../admissionlaw/replay.sh). Use Python 3.10 or later, C++17 with 128-bit integers and the pinned Lean 4.36.0 and Mathlib build. Set `LEAN_EXE` and `MATHLIB_PACKAGES` to override the build paths.

* [25 Lean lemmas](HistoryMass.lean) cover finite collision and selection inequalities, the six-point convex step under its stated hypotheses, the weighted transfer, and numerical implications. [Axiom report](axioms.log) and [audit commands](Audit.lean) cover these lemmas. The physical layout, model, counting and Fourier arguments, and the application of the inequalities to the full prover still require review outside Lean.
* [Independent checks](checks.py) and [results](checks.log) cover a seed-dependent field-five example, all moments by cumulants, the digit histogram by direct multiplication, all integer table energies and the 31 frequency classes by numerical diagnostics. [Physical replay](cases.cpp) recomputes the three inputs and all 96 images, with the [cell checks](examples.py) tied to the previous witness hashes. [Combined arithmetic](joint.py) verifies the six thresholds and the illustrative budget.
* The local research code and checks are separate from ArkLib's production modules. No independent human or second-agent review was performed here.

## Leads from IACR Graphify

The [five records](graph.json) pin the queries, claim identifiers, snapshot and PDF digests. The cited steps suggested the comparisons below. Their distribution assumptions do not prove the Akita estimates.

* [Leftover Hash Lemma(s) Over Cyclotomic Rings](https://eprint.iacr.org/2025/1080), [indexed page 5](http://192.168.1.112:8765/v1/papers/2025/1080/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=5). Classifying collisions by the ideal generated by an input difference suggested checking that each nonzero short difference generates the entire ring.
* [On the Security of KOS](https://eprint.iacr.org/2022/1371), [indexed page 18](http://192.168.1.112:8765/v1/papers/2022/1371/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=18). Counting a rank by independent pivot columns led to counting short descriptions of each possible image space in the two factors.
* [Efficient randomized strong $2$-source non-malleable extractor for any linear min-entropy](https://eprint.iacr.org/2025/1421), [indexed page 17](http://192.168.1.112:8765/v1/papers/2025/1421/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=17). The discussion of partitioning a source motivated testing what happens when the subspace depends on the hash seed. The field-five example explains the need for a new comparison.
* [Forgetful Encryption](https://eprint.iacr.org/2025/1656), [indexed page 15](http://192.168.1.112:8765/v1/papers/2025/1656/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=15). A bounded disclosure can have a quantitative cost. Here the sum of inverse source sizes pays for the actual choice among spaces of different sizes.
* [Sharp Minimum-Distance Lower Tails for RAA Codes](https://eprint.iacr.org/2026/1075), [indexed page 8](http://192.168.1.112:8765/v1/papers/2026/1075/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=8). The two-stage rank count in Theorem 3.3 suggested separating the final-axis case from the other projections before summing over ranks.
