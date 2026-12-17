# Verification and source record

[Summary](argument.md) · [Nonce bound](retries.md) · [Image and response comparison](joint.md) · [Face proof](faces.md) · [Optional character bound](directions.md)

## Literature and consultation

The IACR skill with Graphify supplied [the Akita search](graph.json) and [the character-sum search](biasgraph.json). The two saved PDFs match the SHA-256 values in snapshot f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b. The index URLs require the private network.

* [Akita, ePrint 2026/1983](https://eprint.iacr.org/2026/1983), [indexed page 171](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=171), [saved page](../refs/akita.pdf#page=171). Equation (340) motivates the honest-history problem. Our probability statement is on a restricted joint event. It does not resolve the paper's general per-history question.
* [Exponential sums in linear cryptanalysis, ePrint 2024/1755](https://eprint.iacr.org/2024/1755), [indexed PDF](http://192.168.1.112:8765/v1/papers/2024/1755/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=22), [saved page](exponential.pdf#page=22). This was background reading. The optional argument uses the [classical Kloosterman sum estimate stated by Katz](https://web.math.princeton.edu/~nmk/clauscar53.pdf#page=1).
* [Question sent to Claude Opus 5.5 at xhigh](question.txt) and [returned suggestions](opus.json). The question explicitly offered the IACR skill with Graphify. Claude reported that it did not run that search. Its face-determinant idea led to the [separate test](directions.md). We have no justification for treating individual filtered signs as independent. The direct L4 bound uses only global sign symmetry, the earlier covariance certificate and uniform-shell conditioning. None of the numerical conclusions rely on a model's assessment.

## Why the setup comparison is exact here

The pinned [Akita field stream](https://github.com/LayerZero-Labs/akita/blob/b5cd0fb1736bcbfc7ce39d4f96d4a19095471f96/crates/akita-types/src/proof/setup/range.rs#L58-L70) calls the field sampler at each position. See [setup.rs](../independent/sources/akita-types/src/proof/setup.rs#L381), the [page implementation and vector](../independent/sources/akita-types/src/proof/setup/range.rs#L58), and the [dependency pin](types.snapshot). The [Fp32 implementation](https://github.com/a16z/jolt/blob/25d87ba68bde9f4a85ac986f5487b2e7b7db2699/crates/jolt-algebra/src/solinas/word.rs#L395-L405) calls [sample_uniform_below](https://github.com/a16z/jolt/blob/25d87ba68bde9f4a85ac986f5487b2e7b7db2699/crates/jolt-algebra/src/solinas/mod.rs#L79-L98). The checked Jolt revision is 25d87ba68bde9f4a85ac986f5487b2e7b7db2699. Git blob IDs are f696b82b8d8d2d90dd8236df1c95a26266ca9aac for mod.rs and b57cf771d24b04f592ee5d9a8d1c6f9384f07441 for word.rs.

At $q=2^{32}-99$ each call takes little-endian 32-bit words until one is below $q$. With an independent ideal XOF for each distinct page, a given output $x<q$ has mass
$$
 \sum_{k\ge0}(99/2^{32})^k/2^{32}=1/q.
$$
The unused tail is again independent uniform. Regenerating the same page repeats every value, so there is only one random variable per setup address. The [first page check](faces.py) reconstructs the seed-31 test vector directly by SHAKE256. It tests byte order and labels. It cannot prove that any deterministic expansion has the ideal law. The stronger comparison in this directory concerns only the ideal paged model and the pinned sampler. The previous transfer remains relevant to other noise models.

## Replay

Run in the private research directory. The replay reads the existing Lean and Mathlib installation. The C++ control uses a temporary build directory here and removes its own executable.

~~~sh
bash fullrank/replay.sh --local
bash fullrank/replay.sh
~~~

The first command checks only the new material. The second includes all earlier runs. This investigation ran [the previous replay](prior.log) and [the local replay](local.log) successively. They passed 271 earlier tests and 14 new ones. The three control tables passed 24 rank assertions. The [Lean log](lean.log) records twelve new finite or analytic lemmas, including the direct exhaustion comparison, under the standard axioms only. The covariance and sampler assumptions, affine fibers, determinant and quotient proofs, class integration and full joint theorem remain outside Lean.

* [Geometry](faces.py) checks the preset, reserved slots, complete triples, projected windows, coefficient counts and page vector. The [tests](test_fullrank.py) compare the algebraic image prediction to direct modular elimination on small systems, including all pairs of degree-below-four polynomials over the three-element field with unit challenge. The tests of degree 128 are examples. The field-size argument in the note is needed for the general case.
* [Pricing](pricing.py) and [direct integration](universal.py) use rational arithmetic with upward grids and roots from [the earlier certificate](../trio/certificate.py). Each [stored row](universal.json) lists the class, collision bits, bookkeeping exponent, band index, band label, tilt in millionths, percentage for partial 9, percentage for partials 1 and 2, single-partial estimator, slope rounded up at $10^{12}$, constant rounded up, uncapped bit count and charged bit count. Special faces use the explicit multiples of $1/Q$ instead of the bookkeeping exponent.
* [Decimal replay](reprice.py) recalculates all 893 log moments in each of the two 1.1 billion tables using the earlier high-precision reference functions. It checks each upward shift and moment and the final scaled totals. Both [totals](decimal.log) agree with the reported upward rounding. It shares the earlier source moment constants, band allowances and pre-candidate charges, so it is a cross-check of this combination rather than an independent proof of the earlier results.
* The [exploration directory](exploration/) contains interim searches and superseded estimates. Only the scripts in the replay define the final calculations. The source snapshot, full logs and consultation stay local. No upstream change is required.
