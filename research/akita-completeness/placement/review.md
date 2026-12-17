# Evidence and limits

Run the private check from the research directory with

    bash placement/replay.sh

The [saved log](replay.log) includes the previous independent Rust packing check, all earlier numerical certificates in the replay chain, 90 earlier Python tests, [12 new tests](test_placement.py) and the [seven new Lean lemmas](Placement.lean). Lean 4.36.0 ran with warnings treated as errors. The reported axioms are subsets of propext, Classical.choice and Quot.sound. The [main probability comparison](argument.md) and the [application of the rank argument](rank.md) are mathematical drafts with checked components. Lean does not check the whole theorem or the correspondence of every implementation path.

## What was checked

* [Geometry](layout.py) checks the pinned schedule and all 70 output positions, including every B1 overlap for each restricted A2 row. [Arithmetic](certificate.py) recalculates all margins, both windows and the two earlier low-plane bounds with the new exceptional probability. The [output](bounds.json) includes all 306 admissible root blocks. Each bound is for a fixed root. The count does not require the root to be drawn uniformly.
* [Lean](Placement.lean) checks the packed projection formula, its inverse identity, the norm identity behind short-digit injection, the reconstruction count given valid prefix pivots, the nondegenerate multiplication test, the negacyclic 16-pair recurrence and the final dimension inequality. Establishing the pivot hypotheses, the invariant subspaces and the observation order is the work of the written proof.
* Independent tests include direct packing with both CRT signs, pivot counts over a small field, dual constraints without a full extension-field line, and averaging over a variable-rank family of maps. An odd number of pairs breaks the shift separation test. A cyclic shift loses the triangular property. Omitting the half-dimension argument makes the scalar count inconclusive at row 3, block 22. These are controls on the method.
* We use the [schedule and revision](../refs.md) and the [fp32-specific compression dimensions](../independent/sources/akita-params/src/compression.rs#L247). The [outer profile](../independent/sources/akita-params/src/schedule/profiles.rs#L208) computes the ladder on all logical slices together. The [layout code](../independent/sources/akita-params/src/witness.rs#L337) and [quotient order](../independent/sources/akita-params/src/layout/relation_rows.rs#L133) fix the addresses. The paper's illustrative byte count is separate.

## IACR and consultation

The [IACR Graphify results](graph.json) point to [Akita, 2026/1983](https://opencryptology.org/2026/1983/text). The pinned PDF hash matches the local file. See [shared setup on page 32](../refs/akita.pdf#page=32), [slices on pages 35–36](../refs/akita.pdf#page=35), [partial openings on pages 41–42](../refs/akita.pdf#page=41), [responses on page 44](../refs/akita.pdf#page=44) and [ring equations on page 54](../refs/akita.pdf#page=54).

Claude Fable 5.2 was explicitly invited to use its IACR skill and Graphify. Its [first response](placement-response.txt) reported a blocked lookup and suggested an independence shortcut that would discard shared setup constraints. The [follow-up](pivots-response.txt) confirmed prefix reuse and raised the cyclic-shift issue. The actual displacement is on the linear stream. The multiplier count uses the full degree-64 field. The [compression discussion](finalcheck-response.txt) raised the issue of biased digits. Injection bounds the whole product measure before any test. We do not use a claim of conditional digit uniformity. The [shift discussion](shift-response.txt) checked the separation argument. The coordinate counts and the ordered group argument are supplied in [rank.md](rank.md). These opinions are recorded for review. The proofs and calculations stand on their own.

## Remaining work

The root support, fixed opening point, single-group direct route and independent ideal draws are substantive hypotheses. For general roots the placement arithmetic still holds. One must prove a new rank or concentration bound or show why a low-entropy source is harmless. In particular, the six spare images in this calculation cannot supply a second row. Even within this family the combined L4 energy and exhaustion bounds remain open. Nothing in these notes establishes the whole completeness claim in [Theorem 10.9](../refs/akita.pdf#page=73).
