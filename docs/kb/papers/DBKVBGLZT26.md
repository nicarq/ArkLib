---
kind: paper
bibkey: DBKVBGLZT26
title: "Akita: A High-Performance Lattice-Based Polynomial Commitment Scheme"
year: "2026"
bib_source: blueprint/src/references.bib
canonical_url: https://eprint.iacr.org/2026/1983
source_metadata: ../sources/DBKVBGLZT26/metadata.yml
status: seeded
related_modules:
  - ArkLib/Commitments/Functional/Akita/Slicing.lean
  - ArkLib/Commitments/Functional/Akita/SourceBinding.lean
  - ArkLib/Commitments/Functional/Akita/WeakBinding.lean
  - ArkLib/Commitments/Functional/Akita/TraceEvaluation.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean
  - ArkLib/Data/Lattices/CyclotomicRing/SetupView.lean
  - ArkLib/Data/Lattices/CyclotomicRing/SharedSetup.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutVecTree.lean
  - ArkLib/ProofSystem/VanishingCheck/DigitRange.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutBlockFinder.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean
  - ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutTreeFinder.lean
  - ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean
  - ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean
  - ArkLib/ProofSystem/RingSwitching/Lift/MixedDegree.lean
  - ArkLib/ProofSystem/RingSwitching/Lift/PowerLadder.lean
---

# DBKVBGLZT26

## At A Glance

`DBKVBGLZT26` is Akita, a recursive lattice-based polynomial commitment scheme and the successor of
Hachi ([`NOZ26`](NOZ26.md)). It adds a recursion and a cheaper knowledge-extraction argument
(checkpoint extraction) to the non-recursive Hachi that ArkLib already formalizes. The formalization
is tracked in [#1378](https://github.com/Verified-zkEVM/ArkLib/issues/1378); the generic extraction
layer is milestone M0 ([#1472](https://github.com/Verified-zkEVM/ArkLib/issues/1472)).

## What ArkLib Uses From This Paper

- **Sliced source commitment (§4.5, Definition 10.21 and Corollary 10.25).**
  [The layout](../../../ArkLib/Commitments/Functional/Akita/Slicing.lean) implements
  (43) and (44), including padding within each polynomial and the change of ring degree.
  Every input coefficient is zero or reads one fixed inner coefficient. The full family
  of inputs determines all the digits.
  [Source binding](../../../ArkLib/Commitments/Functional/Akita/SourceBinding.lean)
  compares two certified openings of the same stack (45). If the source projections
  differ, `SourceShape.accepts_collision` verifies a nonzero kernel vector for one of
  the two matrices. The outer radius is the certified alphabet diameter. The inner
  radius uses both coefficient profiles as in (174). Different decoded tables suffice
  for any fixed decoder of the recomposed blocks.
- **One-group weak binding (Definition 10.22 and Lemma 10.23).**
  [WeakBinding](../../../ArkLib/Commitments/Functional/Akita/WeakBinding.lean) adds
  the unsliced partial commitment (70) to the sliced source commitment. The trace
  route reconstructs each partial across native subcolumns, checks its contraction
  against the source (66) and checks the batched scalar target (101).
  `FoldShape.accepts_collision` needs just the certified source and partial rows.
  It verifies a solution for D if partial digits differ. Otherwise, a difference in
  the source projection gives a solution for A or B. `FoldShape.successTag_of_weak`
  connects this reduction to the success test of Lemma 10.20 on any common setup
  with the specified views. For A, the test uses the upper bound κ′β + κβ′ from
  the profiles in (174). For B and D, it uses the certified alphabet diameter.
  A change of certificate factors alone does not count.
- **Evaluation trace for one opening group (65)–(66) and (95)–(98).**
  [TraceEvaluation](../../../ArkLib/Commitments/Functional/Akita/TraceEvaluation.lean)
  derives the weights and observation from the packed opening point. CompPoly puts
  the low bits first, so the vector lists packing, position and block coordinates.
  Each block has exactly 2^posBits positions. Only the block axis admits padding.
  `TracePoint.traceDot_eq` identifies the normalized trace with a dot product
  against the inverse of ψ. Pairing against unit vectors decodes each stored
  coordinate. Absent blocks contribute zeros. `TracePoint.trace_eq_iff` clears
  the invertible denominator d_A/k in (97). `TracePoint.row_eq_eval` identifies
  the left side of (98), computed on full-ring partials, with the multilinear
  evaluation of the decoded table.
  `Opening.weak_iff_trace` identifies the weak opening with authentication, correct
  partials and a single weighted evaluation of the decoded messages.
- **Corollary 10.11 (heterogeneous-coordinate CWSS accounting).** A round samples a tuple over
  sets `X_{i,u}` and needs `k_{i,u}` distinct values at coordinate `u`. ArkLib renders the star
  condition as `CoordinateWise.IsBlockSpecialSoundFamily`, one star with an alphabet and a
  threshold per coordinate as `CoordinateWise.Block`, and the two quantities of the corollary as
  `Block.arity` (`1 + ∑ u, (k u - 1)`) and `Block.error` (`∑ u, (k u - 1) / |X u|`).
- **Definition 10.12 and Lemma 10.14 (nested and mixed stages).** A round has a
  `CoordinateWise.Layout`, a sequence of blocks: a flat round is one block, a nested round is one
  coordinate per block (`Layout.nested`), and plain `k`-special soundness is one block with one
  coordinate (`Layout.single`). `Layout.IsTree` is the tree condition: the children of block `b`
  below every prefix form a star of that block. `BlockCWSSStructure` gives every challenge round a
  layout, with the tree shape `BlockCWSSStructure.toShape`, the leaf count `treeSize` and the
  error sum `knowledgeError`.
- **Lemma 10.13 (interpolation on a nested tree).** `MvPolynomial.NestedEvaluationTree` has an
  arity per level, and `Rewinding.VecTree.toNested` and `Rewinding.VecTree.eq_zero_of_vanishes`
  read the challenge tree of a VCVio rewinding finder as such a tree and give its zero test.
  `Layout.isTree_iff_vecTree` reads a tree of a layout as a structured `Rewinding.VecTree`.
- **Lemma 7.1 (mixed-dimension ring switch).** The
  [mixed-degree lift](../../../ArkLib/ProofSystem/RingSwitching/Lift/MixedDegree.lean)
  uses a common coefficient ring and one embedding into the evaluation field. Each row has
  its own presentation, degree and quotient. Honest quotients work at every point for true
  rows. If a row of degree `d` is false, all rows can pass together at most `2d − 1` points,
  provided each quotient is fixed before the challenge and has degree below its modulus.
  The VCVio event bound is `(2D − 1)/|F|` for a common degree bound `D`. For a fixed
  `LiftedWitness`, the same argument bounds the points passing `checkAt` for a false equation.
  The [power ladder](../../../ArkLib/ProofSystem/RingSwitching/Lift/PowerLadder.lean) gives
  the prefix formula in part (3) for widths that are powers of two. The caller still supplies
  the commitment, shared witness addresses and batching protocol.

## Main ArkLib Touchpoints

- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/Layout.lean)
  defines blocks and layouts, with the special layouts and their arities.
- [`SetupView.split`](../../../ArkLib/Data/Lattices/CyclotomicRing/SetupView.lean) implements (35). Matrix
  entries occupy a prefix in row-major order, with consecutive coefficients per entry.
  Replacing a prefix with a fresh uniform matrix preserves the joint law of overlapping views.
  [`SharedSetup.advantage_eq_sum`](../../../ArkLib/Data/Lattices/CyclotomicRing/SharedSetup.lean)
  proves the probability claim of Lemma 10.20(i), equation (168), for any family of splits
  into a matrix and a tail. One successful tag per run gives equality for the constructed
  solvers. With expected reported cost at most `T`, discarding outputs above a positive
  threshold `t` adds at most `T / t` once across all tags, as in (169). This bounds the
  probability loss. A strict time limit, embedding cost and seed expansion remain open.
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean)
  defines the structure with a layout per round, and maps the homogeneous structure of
  [`FMN24`](FMN24.md) into it with the same tree shape (`CWSSStructure.toBlock_toShape`). The
  coordinate-wise special-soundness predicates (`Basic.lean`), the binary append theorems
  (`Composition.lean`, `Guarded.lean`) and the packages (`Package.lean`, `Escape.lean`) take such a
  structure; a homogeneous one enters through `CWSSStructure.toBlock`
  (`Verifier.coordinateWiseSpecialSoundWith_toBlock_iff`).
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutVecTree.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutVecTree.lean)
  reads a tree of a layout as a structured `Rewinding.VecTree`.
- [Digit range](../../../ArkLib/ProofSystem/VanishingCheck/DigitRange.lean) pairs the
  roots of the balanced alphabet as in (79). Products are evaluated at Boolean
  positions before interpolation. For (80), one invalid digit bounds the passing
  probability by the number of variables divided by the field size. When (80) holds on
  every path and the two branches at each node have distinct labels, interpolation
  gives the pointwise range statement in Lemma 10.37(i). For a sum-check input whose
  Boolean evaluations are the weighted residuals, membership in `Sumcheck.sumcheckLang`
  is equivalent to the claimed value of the range sum.
  Under the same hypotheses over a prime field, each selected centered
  digit has absolute value at most half the alphabet size. The individual sum-check stages
  and their extraction costs remain open.
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutBlockFinder.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutBlockFinder.lean)
  relates a block to VCVio's block finder: a family of `1 + ∑ u, (k u - 1)` points is a star
  exactly when its image is a block star (`isBlockSpecialSoundFamily_iff_isBlockSpecialSound`),
  every block star is the image of a star family, and on a block with nonempty alphabets
  `Block.error` and `Block.arity` read in `ℝ≥0∞` are the error and the cost of
  `OracleComp.isFinder_blockFinder` (`Block.coe_error`, `Block.coe_arity`), so the finder's contract
  holds at `Block.error` and `Block.arity` (`Block.isFinder_blockFinder`). With
  `LayoutVecTree.lean` and `LayoutTreeFinder.lean` it is one of the three files of the
  coordinate-wise special-soundness layer that import the VCVio rewinding finder. `CoordEq` is
  VCVio's `Function.DiffersOnlyAt`.
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutTreeFinder.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutTreeFinder.lean)
  runs VCVio's multi-round block finder `OracleComp.blockTreeFinder` on the blocks of a layout
  (`Layout.treeFinder`). Its contract has the stars of the blocks as node predicate, `Layout.error`
  as error and `Layout.arity` as cost (`Layout.isTreeFinder_treeFinder`), and the leaves of a
  returned tree form a tree of the layout
  (`Layout.isTree_of_mem_support_runFinder_treeFinder`). The finder is computable given computable
  samplers of the points: VCVio takes the order of the coordinates and of every alphabet from their
  `FinEnum` instances.
- [`ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean`](../../../ArkLib/Data/MvPolynomial/NestedEvaluationTree.lean)
  and
  [`ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean`](../../../ArkLib/Data/MvPolynomial/VecTreeInterpolation.lean)
  hold the interpolation lemma and its bridge to the finders.
- [`ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean`](../../../ArkLib/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean)
  appends structures with layouts along protocol append (`BlockCWSSStructure.append`), with the
  shape of the append the append of the shapes (`BlockCWSSStructure.toShape_append`). It is ArkLib
  composition infrastructure for the structures with layouts, not a statement of the paper.
- Tests: `ArkLibTest/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockStructure.lean`,
  `ArkLibTest/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutBlockFinder.lean`,
  `ArkLibTest/OracleReduction/Security/CoordinateWiseSpecialSoundness/BlockComposition.lean`,
  `ArkLibTest/OracleReduction/Security/CoordinateWiseSpecialSoundness/LayoutTreeFinder.lean`,
  `ArkLibTest/Data/MvPolynomial/VecTreeInterpolation.lean`.

## Version Notes

- Definition and theorem numbers refer to the revision of 22 November 2026 (179-page PDF of ePrint
  2026/1983). Definition 10.15 is the extraction experiment, Definition 10.16 the checkpoint
  structure and Theorem 10.17 checkpoint extraction. Issue #1378 cites the revision of 2026-10-11,
  in which the last two are numbered Definition 10.15 and Theorem 10.16.
- In this revision, Lemma 10.14 (ii) and Theorem 10.17 are stated for oracle keys that hold the
  statement and the prover messages only, which is what `fsChallengeOracle` does. The earlier
  hypothesis that the key encodes the earlier challenges is gone. Two facts replace it: the
  transcript prefix is reconstructed from the entries of earlier stages, and two runs on tables that
  differ at one address agree up to the first query to it.

## Known Divergences From ArkLib

- Weak binding covers a single uncompressed group with coefficient bounds. The
  collision theorem allows arbitrary position weights and scalar observations.
  It takes two weak openings and their factors in the inner ring. Constructing a
  transcript tree and bounding the probability of a collision remain open.
- The trace specialization starts at a common packed point after tensor reduction.
  It uses the fixed subring for an odd prime q and 2k dividing d_A, without needing
  a field structure on this subring. For (101), the caller supplies weights ϑθ
  and target ∑ ϑ · ṽ, where ṽ already includes the tensor factor θ. For arbitrary
  weights the resulting equation alone cannot determine each claim's value.
  This leaves the tensor protocol and its nonzero check, the digit weights (99)
  and the probability bound for public batching outside the result.
- Source binding takes the two matrices as inputs and uses the uncompressed rows.
  It permits any positive slice count, including empty slices. It derives the message
  on stored blocks and leaves unpacking and grid extension to the fixed decoder.
  It compares two coefficient certificates on a common layout and alphabet from the
  range check. It does not compare arbitrary schedules, use Euclidean certificates
  or extract these certificates from transcripts.
- `BlockCWSSStructure` is a temporary name. It coexists with `CWSSStructure` while the consumers
  of the latter move over. Then it takes the name `CWSSStructure`, and today's structure becomes
  `HomogeneousCWSSStructure`. The star family carries the temporary name
  `IsBlockSpecialSoundFamily` for the same reason.
- A threshold `k u` of `0` or `1` asks for no sibling at that coordinate. The paper requires
  `k ≥ 2`. `Block.Admissible` states `1 ≤ k u ≤ |X u|`, the range in which a star can exist.
- `Block.error` and `BlockCWSSStructure.knowledgeError` are sums. They are the failure probability
  of the search for siblings in each coordinate fibre of a uniformly sampled centre, not a
  collision probability of independent samples. They get that meaning from VCVio's block finder
  `OracleComp.blockFinder`, which draws the siblings of each coordinate without replacement, so no
  two children collide; on a block with nonempty alphabets its error is `Block.error` read in
  `ℝ≥0∞` (`Block.coe_error`).

## Open Formalization Gaps

- The knowledge error and expected tree size of Corollary 10.11 and Lemma 10.14 (i) as statements
  about an extractor. The tree finder of a layout exists (`Layout.isTreeFinder_treeFinder`, with
  error `Layout.error` and cost `Layout.arity`). Three pieces remain: a finder over every block of
  every round of a `BlockCWSSStructure`, whose block index is a lexicographic sigma type and not
  `Fin n`; the bridge from the returned `VecTree` to an accepting `ChallengeTree` of `toShape`; and
  the legacy rewinding instance of [#1410](https://github.com/Verified-zkEVM/ArkLib/issues/1410),
  which runs a prover on the challenges of a tree.
- The bridge from `Layout.nested` to `Rewinding.VecTree.toNested`: the points of a nested layout
  are `Fin 1 → A b`, so the tree is transported along a round-wise equivalence first.
- Mixed trees with a Fiat–Shamir factor, and checkpoint extraction (Definitions 10.15 and 10.16,
  Theorem 10.17). Everything after the interpolation lemma is open; the design is tracked in
  [#1472](https://github.com/Verified-zkEVM/ArkLib/issues/1472).

## Source Access

- Source metadata: [`../sources/DBKVBGLZT26/metadata.yml`](../sources/DBKVBGLZT26/metadata.yml)
- Public reference: [`blueprint/src/references.bib`](../../../blueprint/src/references.bib)
