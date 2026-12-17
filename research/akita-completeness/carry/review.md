# Evidence and remaining work

The [first part](argument.md) covers the probability model, nonce selection and T1. The [second part](next.md) covers T2 and totals. Use [the recorded replay](replay.log) or run the following from the private research directory.

    bash carry/replay.sh

The run repeats the earlier compression, selection and projection checks, re-executes three arithmetic scripts with assertions, compares their full JSON outputs, runs 17 new tests and checks two new theorems in Lean 4.36.0 with warnings treated as errors. The combined run reports 55 Python tests. This is a mathematical and layout calculation using the saved public inputs. It is not a production prover run.

## Which results are verified where

* [AkitaCarry.pivotBudget and AkitaCarry.localAverage](Local.lean) check the finite fiber count and the uniform-slice summation given its translations. Their reported axioms are propext, Classical.choice and Quot.sound. The protocol reduction, rank constructions, tail estimates, and the correspondence of honest executions to this model have not been formally verified in Lean.
* [bounds.py](bounds.py) verifies the relevant profile constants, exact colex mixtures, digit and CRT budgets, tail arithmetic and 128th moment. The [tests](test_carry.py) compare the moment against an independent cumulant calculation, check the exponential tails at higher precision, exercise small-field counts, and detect the insufficient dimension-only argument for a one-entry edge. An initial test exposed unnecessary rounding in the small exponential factors. Raising the precision of the outward rounding to 144 bits brought each one-draw estimate within the last printed decimal unit of the independent calculation.
* [aligned.py](aligned.py) and [blocks.py](blocks.py) check exactly which ranges are exposed in the two extensions. A first attempt at a pivot range dropped one endpoint on each side. A native group has 11 planes and a degree-2,048 column contains eight planes, so one column of separation need not prevent overlap. The final test drops two and checks each selected column against the row boundaries. The smallest remaining rank margin for the aligned blocks is 8,192 bits at block 27.

## Paper and implementation

The [IACR Graphify search](graph.json) points to the shared public matrix stream on [frozen page 32](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=fbb8a3c400def2ce2b19e95cc56b3d8160301535e1658e3a53343e8b6e0b1a65#page=32), the averaged nonce condition on [page 73](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=fbb8a3c400def2ce2b19e95cc56b3d8160301535e1658e3a53343e8b6e0b1a65#page=73), and the response checks on [page 163](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=fbb8a3c400def2ce2b19e95cc56b3d8160301535e1658e3a53343e8b6e0b1a65#page=163). It supplies source leads. The counts and conclusions here are new deductions from the local layout and model.

See the [public paper](https://eprint.iacr.org/2026/1983), the [searchable version](https://opencryptology.org/2026/1983/text), and the [saved PDF](../refs/akita.pdf). In particular Section 3.3 gives the full-field lift, (35) gives the common setup order, (57) determines the early partials, (73) to (76) give the response and witness, Figure 4 gives the ordinary outgoing point, Lemma 10.7 gives the retry law, and (154) is the final averaged objective. Appendix K.4 discusses why a pointwise digit bound need not suffice.

The [implementation snapshot](https://github.com/LayerZero-Labs/akita/tree/b5cd0fb1736bcbfc7ce39d4f96d4a19095471f96) provides the [profile](../witness/input/fp32_dense.aks), [T, E and Z indexing](../independent/sources/akita-params/src/witness.rs#L257), [centering threshold](../witness/input/decomposition.rs#L15), [packing](../independent/sources/akita-types/src/field_reduction.rs#L362), [unfiltered challenge stream](../refs/stream.rs#L10) and [nonce rule](../witness/input/fold_grind.rs#L193). This analysis uses the pinned profile, which differs from the illustrative paper schedule. It does not extend to arbitrary schedules or setup offloading.

## Mathematical critiques

Three text-only Claude consultations were used. The raw answers include proposals and mistakes. None is a verification result.

1. [Question](question.txt) and [answer](opinion.txt). The kernel calculation for the unconstrained setup was useful. The actual tape is one flat vector. Grouping it into multiple independent copies of the original root tape would invalidate the result. The full-observation kernel can indeed have zero projection onto A2.
2. [Local observation question](second-question.txt) and [answer](second-opinion.txt). The rank objection would apply if unrelated rows had been exposed. The final calculation uses exactly the local feeding rows, counts the rank of those rows, and explicitly subtracts the two possibly partial rows. The partial-edge issue needs a separate proof. The last row is charged in full.
3. [Dual count question](final-question.txt) and [answer](final-opinion.txt). The initial codimension-only estimate on the single-factor dual is insufficient. The full digit encoding is injective on one component of a short polynomial, giving $64^{256}$ possibilities by pivoting after undoing the multiplier. This replaces the preliminary numerical estimate for this term. The test fails the weak bound and accepts the stronger one. The special 256-scalar observation is uniform by a unit in the originating nonzero T0 row. At degree 128 the conservative alphabet is $33^2$ because projection acts on physical coefficients after trace packing. Raw logical digits have the smaller alphabet of 16.

## Remaining mathematical gap

The [previous selected-digit tail](../selection/transition.md) compares four complete rows to a joint product law while treating the other contributions as offsets. The new result permits different exposures for different energy estimates. Identical random rows can satisfy every single-row estimate while providing only one row of randomness. The two statements cannot yet be composed.

The next direct target is a bound on mixed low-digit moments using local observations for exactly the rows appearing in each moment. It must account for the functions of the same setup that supply the other offsets. A test with two identical rows and opposite challenges should be included to rule out an invalid product assumption. For arbitrary roots, also cover the S2 blocks whose dependency sets meet the nonlinear quotient and compression suffix, and the rank-deficient cases where the local tail rank test fails. This still leaves the high digits, remaining opening energy, later retries and the terminal payload. The low-admission family from the [previous example](../compression/examples.md) is consistent with every assertion here.
