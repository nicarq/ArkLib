# Checks and scope

Run from the private research directory with

    bash images/replay.sh

The [saved log](replay.log) includes the previous independent Rust packing checks, 117 previous tests, [16 new tests](test_images.py), regenerated JSON comparisons and the Lean checks. The new tests exercise Gauss sums for all multiplicative characters of a small prime field, unequal children with shared ratios, different half-face laws, trace exceptions, the +16 carry, aligned outputs, placement, cap boundaries and direct decimal recomputation of all exponent choices. The decimal joint recomputation reuses the earlier certified low-plane factor and recalculates the other factors. These finite controls do not verify the whole protocol.

The [Lean file](Images.lean) checks the power remainder on a bounded interval, the product bound, the centered finite-sum inequality, and three energy implications under their stated hypotheses. Lean 4.36.0 reports only subsets of propext, Classical.choice and Quot.sound. The score recurrence, affine rank reduction, protocol correspondence, and end-to-end completeness theorem have no full Lean proof here. The [search script](scan.py) chooses parameters using floating arithmetic. The reported [joint](joint.py), [sparse](sparse.py) and [anchor](anchor.py) probabilities use rational upper bounds for the chosen values.

## Sources and independent input

* The [Graphify result](graph.json) identifies [Akita 2026/1983](https://opencryptology.org/2026/1983/text). Its SHA-256 for the PDF matches the [local copy](../refs/akita.pdf). The argument uses [equations (21)–(22)](../refs/akita.pdf#page=23), [the shared tape](../refs/akita.pdf#page=32), [tensor reduction](../refs/akita.pdf#page=40), [partial openings](../refs/akita.pdf#page=42) and [the completeness objective](../refs/akita.pdf#page=73). No bound in this directory is attributed to a Graphify summary.
* [Pinned revision and size](../refs.md), [input schedule](../witness/input/fp32_dense.aks), [packing](../independent/sources/akita-types/src/field_reduction.rs#L401) and [transcript codec delegation](../independent/sources/akita-transcript/src/proof_stream.rs#L702). Independent uniform ideal endpoints are a model assumption. This does not certify the concrete hash implementation or its byte-to-field distribution.
* Claude Fable 5.2 was invited to use its own IACR skill with Graphify on [both](partial.txt) [questions](gauss.txt). The [first response](partial-response.txt) stressed the equal-row obstruction and dependence across coordinates. Its suggested heuristic and additional endpoints are not used. The [second response](gauss-response.txt) examined the equal-law Fourier recurrence and stressed the need to account for all coordinates and the full extension field. Both refer to catalog or Graphify results. Neither reply verifies the subsequent unequal-law version, the rank argument or the final certificate. Those are derived locally.

## What to check next

The smaller observation tree can retain exactly one row while forgetting much of the first setup window. For each other source row seek a projection that exposes only its required input and earlier equations. Measure the rank increment for each T3 group separately. When these groups use different projections, retain the common weight needed for the joint moment or use the weaker marginal image-only route. There is no justification for declaring a full setup random after observing it.

For the partials the central issue is how much randomness remains **across positions given earlier lanes**. A collection of marginally uniform T2 images need not meet the face condition. A useful next intermediate theorem would handle a row of T2-derived digits with a few affine dependencies and prove its moment with explicit losses, avoiding guesses of all other rows. Compression and previous selections must remain in the probability calculation. No inference from the aligned partial array to an honest execution is warranted.
