# L3 rejection across honest histories

[Argument](argument.md) · [Exact bounds](cost.tsv) · [Replay cases](results.tsv) · [Verification](replay.log) · [Literature search](graph.json)

For the 30-variable fp32 direct schedule, the proof remains **73,231 bytes**. The calculations use the existing unfiltered proposals and all 4,096 attempts. They add no test to the prover or verifier.

## What can be bounded for every fixed root?

Fix any admissible root witness and ordinary opening point independently of setup. Let $J$ denote reaching L3. Let $p$ be the conditional rejection probability of one fresh L3 coefficient proposal at that history. Let $R$ be a computable upper score for $p$. Define $G$ from the same witness after removing 90 of the 300 T2 matrix images and replacing all 192 binary compression cells with worst-case energies. The [definition](argument.md#charging-the-unobserved-images) uses only the remaining cells. The statement in the [ideal experiment](argument.md#experiment) is

$$
\Pr[J\land R>G+0.220]<2^{-167}.
$$

In particular, for **every** threshold $a$,

$$
\Pr[J\land p>a+0.220]\le\Pr[J\land G>a]+2^{-167}.
$$

Taking $a=0.740$ and accounting for retries gives the same error budget for the probability of running out of nonces,

$$
\Pr[J\land\text{L3 coefficient exhaustion}]
\le\Pr[J\land G>0.740]+2^{-167}.
$$

The integer calculation reserves room for $0.960^{4096}$ inside the displayed error term. The exceptional mass is **joint** with reaching the indicated histories. Dividing by a possibly small class probability would change the bound. The inequalities allow the remaining cells to depend on the very images that were removed.

A sufficient rank check on the root alone allows a different $G$ with only 60 T2 images left. For each row of the table, use its own $G$. The two inequalities stand separately.

| Root condition | Removed images | Allowed excess | Residual cutoff | One-attempt cutoff | Added exhaustion probability |
|---|---:|---:|---:|---:|---:|
| All fixed roots | 90 | 0.220 | 0.740 | 0.960 | $<2^{-167}$ |
| Tail columns span the root image in both components | 240 | 0.369 | 0.624 | 0.993 | $<2^{-32}$ |

## What is left?

A [separate counting result](argument.md#nearly-constant-raw-responses) covers a concrete stress case. For each prefix before L2, the chance that any active position of a selected response has 126 or more equal coefficients out of 128 is below $2^{-70}$. Controlling mixed patterns of the low digits remains necessary.

A complete answer requires a bound on $\Pr[J\land G>a]$ for arbitrary inputs. This is still open. The remaining inputs to $G$ are the L2 response digits, partial openings and uncovered images. A simple sufficient test in either row is that every residual column, plus 4,816 for each removed cell in it, costs at most 44,000. The actual test trades high and low columns against each other. Neither test asserts that a given root will pass on every setup.

[Eleven recalculated histories](results.tsv) meet the first cutoff and four certified examples also meet the second. Five histories exceed the older sufficient per-column limit of 46,000. All entries labelled ppm are upper bounds rounded up in millionths. Each input hash matches the [corrected response radix replay](../reference/README.md). The cases exercise the test and helped choose parameters. They provide no estimates of how frequently it passes.

The [previous conditional rejection proof](../reference/argument.md) integrates remaining freedom on particular observation classes. Here the probability estimate is over the setup and earlier draws for each fixed root. No statement is made about the L4 distribution after a successful L3 search. The certificate concerns rejection alone.

## Reproduction

Run `bash research/akita-completeness/exterior/replay.sh` in the local ArkLib checkout with the pinned Mathlib build available. It checks 17 lemmas with Lean 4.36 and warnings as errors, regenerates the price table and probability bounds, and rebuilds the physical histories. [Lean](axioms.log) covers the rotation, chord, convex penalty, regrouping, tail and probability inequalities. The sampler comparison, setup rank argument, instantiation and connection to the scheduled implementation are mathematical arguments with executable checks. They are still outside an end-to-end Lean proof.
