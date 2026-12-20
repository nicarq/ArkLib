# Shared images and recursive witness laws

Fix any admitted root and ordinary query before the [ideal shared setup and honest draws](../directl3/argument.md#experiment-and-target). Keep the single-group direct 30-variable fp32 schedule at [73,231 bytes](../refs/schedule-catalog.tsv#L94). All choices in this calculation are made by the analysis. The prover sends no additional data.

**The general completeness claim remains open.** There are two advances for arbitrary fixed requests.

* [Four whole outputs from each T1 window](pairs.md) and [one additional image by halves in each response block](halves.md) reduce the number of actual image prices in the sufficient L3 test from 174 to **160**. The comparisons use different local observations of one setup. They give no joint independence across blocks.
* [Transport through successive first successes](transport.md) controls arbitrary bounded events on later witnesses by expectations on one raw draw per fold. In the L3 and L4 application it suffices to prove $D_{\rm init}+X_{\rm init}\le0.003493047$ for the 1% two-level diagnostic. This number is a sufficient budget. The distribution of the two costs remains unknown for general roots.

## The price of 140 images

Use [the previous price function, moment tests and first-passing hypotheses](../directl3/images.md#separating-one-cell-from-the-rest-of-a-column), $U=10^9$, and this designation.

| Blocks | Jointly uniform images per block on the local nonzero good fiber | Additional images with separate uniform halves |
|---|---:|---:|
| 12, 13, 16–22 | 10 | 0 |
| 23–28 | 4 | 0 |
| 0, 3 | 3 | 1 |
| 1, 2, 4, 5, 10, 11 | 2 | 1 |
| 6–9, 14, 15, 29 | 0 | 0 |
| Total images | 132 | 8 |

Define $T_{140}$ by using the rounded reference mean of $P_{\rm cell}(\min(X,7616))$ for the eight cells of each whole designated image. Use the earlier full-cell reference $X$. For each cell of an additional image let $A,B$ be the logical weighted energies of its first and last 64 coefficients. With $P_{\rm cell}=\lceil P/m\rceil$ the [convex price comparison](../partialrank/PartialRank.lean#L112) gives
$$
 P_{\rm cell}(A+B)\le1+\tfrac12(P_{\rm cell}(2A)+P_{\rm cell}(2B)).
$$
Each half contains 16 weight-one and 48 weight-two digits by the [packing identity](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). The doubled reference energy $Y$ has generating function
$$
 16^{-64}\left(\sum_{j=-8}^{7}z^{2j^2}\right)^{16}
           \left(\sum_{j=-8}^{7}z^{4j^2}\right)^{48}.
$$
For this cell use $1+\lceil\mathbb E P_{\rm cell}(\min(Y,9000))\rceil$. Use the actual cell prices for the remaining 160 images. Use the previous $D$ formula for $D_{140}$, evaluating the price at 7,616 for whole designated images, 9,000 for split images and the actual energy elsewhere. If both doubled halves are at most 9,000 the whole cell is also within that cap. An upper bound for the inventory with every image priced at its respective reference mean is 509,938,793,968 units.

On $T_{140}+D_{140}\le M$, outside the cutoff events, the actual total price plus $D_{140}$ is at most $M+\Delta$. Here $\Delta$ sums the centered clipped prices of 23 whole groups and the average of two centered clipped half prices per extra image. Each half price sums eight digit planes. A zero-source term contributes zero to $\Delta$ since its actual price is below the budgeted mean.

Use the [earlier nonnegative convex polynomial](../directl3/images.md#averaging-before-selection) on $\Delta$. Allocate each of the 31 groups a fixed weight proportional to one plus the floor of the square root of its largest second-moment bound across placements. For each extra image split its weight equally between halves. The two terms therefore have the same normalized scale as a single group with the law of one half. Apply Jensen before dropping unrelated restrictions. This uses separate uniform laws, even if two halves always have the same energy.

For each part separately compare uniform field words with the independent digit reference using the previous upper density $q/(q-99\cdot1280)$. Use this for the expectation of the nonnegative polynomial, before expanding its signed moments. The cutoff charge inside the density factor is
$$
 8\cdot132\Pr[X>7616] + 2\cdot8\cdot8\Pr[Y>9000].
$$
The earlier $2^{-77}$ rank reserve and the two additional exceptions fit $2^{-76}$ after the new exceptions are multiplied by $(251/250)(200/199)$. [prices140.py](prices140.py) uses rational arithmetic and checks that the undoubled half distribution convolved with an independent copy reproduces the reference full distribution. This is an arithmetic control on the reference only.

With $R_i$ denoting reach, $H_i$ exhaustion at level $i$ and $q_3$ the conditional rejection probability of one L3 attempt, the [rounded results](prices140.log) are
$$
 \Pr[H_3]\le 0.003946938+\Pr[R_2,\ T_{140}+D_{140}>520U],
$$
$$
 \Pr[R_3,\ q_3>.98]+.98^{4096}\le0.003944159+\Pr[R_2,\ T_{140}+D_{140}>512U].
$$
The first leaves about 53 ppm of a .004 allocation. The [126-image test](../directl3/images.md) has a smaller fixed charge of .003942 and needs 14 more actual image prices. The tests have different residuals. The new comparison does not establish that either test succeeds more frequently.

As a sensitivity check, [placements.py](placements.py) maximizes the price separately in each block over every designation of the stated sizes, keeping split and whole rows disjoint. This includes placements that a specific root might rule out. All six saved prefixes meet the earlier source budgets, so their $D_{140}$ is zero. The [maximum prices](placements.log) for `separate` and `two` are $520.767U$ and $521.715U$ rounded up. The other four stay below $520U$. Using $522U$ instead gives
$$
 \Pr[H_3]\le 0.003986464+\Pr[R_2,\ T_{140}+D_{140}>522U].
$$
This leaves 13.536 ppm. The larger budget was chosen after checking the six examples. Their maximum gives no bound on the probability in this display.

The [marked version](transport.md#charging-the-mark-against-the-shared-image-prices) gives a second way to price the L4 successor without taking a hard cutoff at $q_3=.98$. The outstanding estimates concern the remaining images and source moments, and the mass of costly L4 successors after a raw L3 pass. Subsequent levels and other aborts remain separate.

## Verification

From the ArkLib checkout run `bash research/akita-completeness/halfrows/check.sh` with the Lean 4.36 toolchain, built Mathlib packages and Python 3.10 or later. The script runs outside the production import tree. It compiles the archived dependencies, [HalfRows.lean](HalfRows.lean) and [Pairs.lean](Pairs.lean), checks the [axioms of 24 new and six reused theorems](axioms.log), and reproduces the [response ranks](ranks.log), [pair ranks](pairs.log) and [price comparisons](prices140.log).

The Lean checks cover the linear projection and translation lemmas, the four-image rank alternatives, the pair anchor and mass union, finite recursive transport and the scalar and weighted price inequalities. The protocol correspondence, entropy and bilinear pattern counts, application of local observations to this packing, and passage from the concrete sampler to these comparisons have written arguments and computational checks. There is no end-to-end Lean theorem for the sampler here.

The six-prefix comparison uses the same staged inputs as [the earlier price replay](../directl3/check-prices.sh). From the research directory, use a fresh working directory to reproduce it.

```sh
(
    set -eu
    src=$PWD
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    cd "$work"
    bash "$src/slices/reconstruct.sh"
    bash "$src/directl3/check-prices.sh"
    python3 -B "$src/halfrows/placements.py" > placements.log
    diff -u "$src/halfrows/placements.log" placements.log
)
```

## IACR Search and Graphify

The [frozen search record](graph.json) identifies the two pages that informed the argument. Both have assumptions that prevent direct application to the shared tape.

* [Multi-Instance Randomness Extraction](https://eprint.iacr.org/2023/409), [indexed page 5](http://192.168.1.112:8765/v1/papers/2023/409/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=5), allows joint entropy even when some blocks are deterministic. It uses independent seeds. Here the useful subset is identified by rank after exposing only the inputs of a pair.
* [Complete Characterization of Randomness Extraction from DAG-Correlated Sources](https://eprint.iacr.org/2026/066), [indexed page 6](http://192.168.1.112:8765/v1/papers/2026/066/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=6), considers independent honest nodes. We keep the same setup through every transition and use the finite conditional kernel instead.
