# Honest rejection at the remaining T1 ranks

On the [unchanged direct fp32 schedule](../refs/schedule-catalog.tsv#L94), the [previous estimate](../affine/README.md) left cases of whole rank zero through eight. Here we rule out several of those cases and lower the reference term in the L3 bound. The **remaining allowance rises from 58,503 to 100,309 parts per billion** under the 0.004 diagnostic. The honest-law expectations still need bounds. Neither the diagnostic nor full recursive completeness follows from the reference term.

Use the [same ideal experiment](../historymass/README.md#experiment) for every admitted root and ordinary query fixed independently of the setup and coins. There is one shared setup tape. Only the probability analysis changes. The proof format, parameters, caps, retries and actual prover remain unchanged. The profile's 73,231 bytes are a planning estimate.

## What an actual miss now requires

Use the [local observations and earlier comparisons](../reverse/README.md#tests-before-observing-the-target), including the [input certificates](../middlelaw/README.md) and [scalar and endpoint tests](../affine/README.md#rank-after-fixing-a-target). The six windows are blocks 23–28. At each residual T2 position $t'$ is the rank of the nine whole T1 products on the kernel after observing the local T0 images and the active target entries. Ranks add the dimensions on the two large components. Keep the previous tests first, with deterministic choices based on the earlier observations and directions.

| Case | Additional restriction on a miss, outside counted exceptions |
|---|---|
| $t'=0$ | [At least six live rows](layouts.md), including when both endpoints are live. Only deficient low-band cases remain. |
| $1\le t'\le8$ | [Fixing all seven interiors leaves no endpoint variation](split.md#every-nonzero-endpoint-increment) on either component. The interiors span the whole rank. |
| $1\le t'\le8$ | The [group tests](cubes.md) fail for every eligible target. For example, an endpoint with a rank-three component on which every triple is independent is covered. |
| $t'=8$ | For each endpoint active on both components, [some other row is parallel on both](split.md#a-rank-eight-consequence). The earlier rank-eight evaluation example now passes. |

The four-basis restriction in [the previous note](../affine/bases.md) still applies. The results do not assume genericity of the input. In particular they leave possibilities such as a single direction shared among several interiors with no usable endpoint. The tests say nothing by themselves about how often that can occur or how much it costs.

## Charging the comparisons

Denote reaching Li by $R_i$, exhausting it by $H_i$, and keep the earlier good event $G$. Use the [no-merge charges](../general/README.md#where-the-two-extra-costs-come-from) with the [new constants and response charge $D$](response.md). Keep $T$ equal to the 36 residual positions in the six windows and the 20 in blocks 15 and 29. On a residual window position let $F_j$ indicate an unmarked window with no available comparison after the expanded tests. Use the [same two-block tests](../affine/README.md#two-more-blocks) for the other 20. On structural zeros the zero offer remains available. With $A_j$ the actual weighted charge capped at one, use
$$
 \mathcal L_T=\mathbb E\left[1_{R_2\cap G}
 \min\left(1,\sum_{j\in T}1_{F_j}A_j\right)\right].
$$
Denote by $\Delta_{104}$ the sum of the other 104 positive excesses over the recomputed uncapped reference offers, including the early selection factor $1.003291$. Then
$$
 \boxed{\Pr[H_3]\le0.003899691+
 \mathcal L_T+\Delta_{104}+\mathbb E[1_{R_2}D].}
$$

Here is why the mean character bounds suffice. Work one weighted slot at a time, before early first-success selection. Drop unrelated stops and restrictions on the nonnegative charge. On its own comparison fibers the slot, its physical row, the target and the test are determined before averaging the remaining variation. On a cube test bound the conditional price by the full polynomial majorant, including at accidental zeros. Expand in output characters. Its constant term has the uniform mean. Every other coefficient uses at most twelve words. For a fixed slot and physical row the band and polynomial are fixed. Thus each absolute coefficient can multiply the [mean absolute bias](cubes.md#averaging-the-multipliers) on the original tape with the test indicator included. Sum these products. This argument never chooses a price after observing the output, and never requires a maximum over characters on an individual tape.

For each slot of weight $w$, let $N_w$ bound the unweighted [polynomial Fourier norm](../general/allowance.py) over its allowed bands. It is below $2^{94}$ and remains valid with the smaller $p,c,h$. Sum over ten possible physical rows, two endpoints and seven interiors. The new fee, before early selection, is at most
$$
 \sum_{j\ \text{in six windows}} w_j N_{w_j}
 \,10(2\cdot2^{-131}+7\cdot2^{-124}).
$$
[Exact arithmetic](response.log) gives less than four ppb after early selection. Additionally allow twenty half-endpoint choices per row, including either orientation of the split, at $2^{-194}$ each. Their weighted cost, the monomial exception and approximation, and the new zero-rank exceptions fit within $2^{-91}$ after selection. The other earlier errors retain $2^{-76}$ and $2^{-159}$. The previous argument for [capping the missed charges](../affine/README.md#charging-actual-misses) applies unchanged. Each term uses the actual joint probability, with no division by the probability of reaching L2.

## What the margin buys

[Pooling on a single proposal](response.md) lets cheap columns offset expensive ones before taking the positive part. The response multiplier falls from seven to at most five, with a smaller multiplier in the low-price region. For the normalized pooled raw excess $D_0$ defined there, a sufficient remaining target is
$$
 \mathcal L_T+\Delta_{104}+
 \frac{321053120000000}{25624340969291}D_0\le100309\cdot10^{-9}.
$$
If both unresolved image costs vanish, 8,006 ppb of $D_0$ suffices. The actual rate is unknown. [Marking a later failure](response.md#carrying-a-later-failure) retains a separate selected continuation term. The distribution reaching L4, L5 and the terminal step, including repeated opportunities for an abort, remains open.

## Verification

Run `bash residualrank/check.sh` from the research directory with Lean 4.36.0 and a Python interpreter with NumPy. The `PYTHON` environment variable can select that interpreter. The [28 audited statements](Audit.lean) cover [finite differencing and the group bound](Derivative.lean), [split and counting identities](Split.lean) and [the response and marked proposal inequalities](Response.lean). Their [axiom dependencies](axioms.log) use only the standard three. Layout correspondence, digit coupling, character orthogonality, the grouping argument and integration on the selected law still rely in part on written mathematics.

[Independent checks](controls.log) cover the cube counts, boundary arithmetic, both component signs in small fields, the [zero-rank support scan](layouts.log), the earlier rank-eight example and 10,125 marked retries. [The search record](sources.md) explains the local Graphify evidence and which ideas transfer.
