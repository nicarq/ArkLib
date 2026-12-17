# Evidence and open questions

Read [selection.md](selection.md) for the unconditional selection identities and [transition.md](transition.md) for the conditional concentration argument. The independent recurrences, numerical checks and finite Lean implications can be replayed with Bash from the research root.

    bash selection/replay.sh

The [log](replay.log) includes the previous extension checks and 14 new tests. [Selected.lean](Selected.lean) proves a retry union upper bound, the total variation inequality for one event, a hinge tail comparison, and the numerical implication for the synthetic example. The complete protocol, the Fourier estimates and the new arithmetic certificates are not formalized in Lean. [estimate.py](estimate.py) was used for exploratory parameter choice. The final inequalities use [tail.py](tail.py) with rational bounds.

## Primary sources

- [IACR Graphify result](graph.json). The [frozen Akita page 70](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=fbb8a3c400def2ce2b19e95cc56b3d8160301535e1658e3a53343e8b6e0b1a65#page=70) distinguishes response grinding from a fixed challenge filter. Its PDF digest matches [the saved paper](../refs/akita.pdf). The search also returned related folding systems. No result from them was assumed to establish the law of these packed digits.
- [Pages 72 and 73](../refs/akita.pdf#page=72) give the admission predicate, fresh nonce calculation and overall completeness statement. [Page 74](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f9e72f5370dda69a8b3260c4fa419d0cccff511d0d5477ebf04232f7183573a5#page=74) describes charging exceptional histories once. See [the public text](https://opencryptology.org/2026/1983/text).
- [Challenge stream](../refs/stream.rs#L792), [nonce selection](../witness/input/fold_grind.rs#L193), [trace packing](../independent/sources/akita-types/src/field_reduction.rs#L362) and [witness layout](../independent/sources/akita-params/src/witness.rs#L385) are from the pinned [public implementation](https://github.com/LayerZero-Labs/akita/tree/b5cd0fb1736bcbfc7ce39d4f96d4a19095471f96). The concrete schedule is distinct from the paper's illustrative parameter set.

## Text-only Claude consultations

The raw answers are preserved for reproducibility. They are critiques and hypotheses, without verification authority.

1. [Initial question](digits-question.txt) and [answer](digits-answer.txt). The one-digit Fourier magnitude is bounded by 0.638. The smaller 0.32 estimate in the response was incorrect. A unit convolution does not imply every coefficient is active. The argument uses the actual weight 31, the 48 packed pairs and the disjoint digit groups.
2. [Moment question](fourth-question.txt) and [answer](fourth-answer.txt). Binary rank loss is real. The test ranges over 128 output coordinates. It does not range over the four challenge labels. The repeated initial support fails, so the test remains an explicit class restriction. The exponential remainder uses the bounded range and fourth moment, with no fifth cumulant assumption.
3. [Conditioning question](stress-question.txt) and [answer](stress-answer.txt). All potential attempts have the reference one-draw law before stopping. The joint upper bound drops earlier failures. The field-to-digit comparison uses a joint density bound before digitization. The moment proof counts one output coordinate per factor. The zero frequency cancels against the reference moment. Nonzero even frequencies vanish by a finite geometric sum. The centered range and the Fourier norm happen to equal 170.5. At the T3 step we integrate a conditional upper bound and drop the nonnegative rank indicator before the independence calculation. No uniformity conditional on a favorable later event was assumed.

## The next calculation

For a fixed honest root, expose only enough setup data to determine the L2 input, its earlier nonce decisions and the other L3 offsets. Measure the rank increment of the 256 designated T2 polynomials, then of the outer B and compression maps. A direct rank failure is evidence against that exposure strategy. It does not establish large digit energy. The earlier examples have sparse T2 inputs, so no claim is made that their 32,768 designated scalar outputs are fresh. The [second moment and sparse-class approach](../extension/notes.md) can cover some histories that fail the new test. General completeness requires a quantitative bound on the remaining mass, including the high planes and later folds.
