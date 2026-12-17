# Verification record for the joint analysis

Run from the private research directory.

    bash joint/replay.sh

[Replay log](replay.log). This repeats the earlier independent Rust replay and the [55 earlier Python tests and Lean checks](../carry/review.md), then regenerates the three new JSON reports, compares them byte for byte, runs [15 new tests](test_joint.py), and checks [Joint.lean](Joint.lean) with warnings treated as errors. It does not change the protocol or run a 30-variable end-to-end prover.

## What the checks establish

* [rows.py](rows.py) checks schedule geometry, integer rank budgets, placement of the 56 root terms, unexposed columns, and the rational T2 tails. [rows.md](rows.md) supplies the argument connecting these to one actual input family in the ideal experiment. This is an algebraic construction, not a reconstructed 30-variable execution.
* [admission.py](admission.py) sums the truncated colex cylinders and the binomial and sign counts with upward rounding. Independent tests use a direct lazy walk, a separate capped convolution for discarded cylinder mass, and finite differences. [admission.md](admission.md) proves the comparisons used by the sums.
* [support.py](support.py) computes the valuation counts and probability thresholds. Tests check small rings by polynomial long division, the counts for each shell in dimension 128, shifted fibers, rotation orbits and packing parities. [tails.py](tails.py) uses floating point only to choose an exponential parameter. It certifies the selected parameter by positive rational Taylor lower bounds, geometric remainder upper bounds and upward dyadic rounding. [The test](test_joint.py) independently evaluates the two-group exponential bound at 60 decimal digits for all 62 bands using the computed moment errors. It caps a loose bound at one, as the rational certificate does. One initial test omitted that cap and caught a value above one in a late band. That comparison has been corrected. [explore.py](explore.py) and [preliminary.json](preliminary.json) are superseded scratch calculations and are excluded from the certificates.
* Lean 4.36.0 checks AkitaJoint.flatten under a nonnegative second difference, AkitaJoint.highDigits under nonnegative weights, decomposition and the two energy bounds, and AkitaJoint.totalEnergy and AkitaJoint.totalEnergyThreeGroups under their explicit partial, response, binary and image allowances. Only propext, Classical.choice and Quot.sound appear. The Fourier bounds, rank reductions, Gaussian comparison, identification of the honest law and the complete probability estimate remain handwritten mathematics.

## Sources and independent critique

The [IACR Graphify search](graph.json) returned [Akita](https://eprint.iacr.org/2026/1983), especially [Theorem 10.9 on page 73](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=73) and [the continuation on page 74](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=74). The [fold equation on page 44](http://192.168.1.112:8765/v1/papers/2026/1983/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=44) and [pinned implementation](../refs.md) determine the challenge and digit layouts. [LEASH](https://eprint.iacr.org/2026/2898), [Proposition 4.4 on page 6](http://192.168.1.112:8765/v1/papers/2026/2898/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=6), uses conditional moments with a different challenge distribution. No numerical constants or completeness claim were transferred. See the [saved PDF](leash.pdf).

Claude Fable 5.2 was consulted on the [general Fourier strategy](opinion.txt), [parity kernel](parity-opinion.txt) and [cubic comparison](hinge-opinion.txt). The transcripts are suggestions. Several points required independent resolution.

* The all-even kernel is real. The argument bounds its contribution to the four particular moments, without assuming a uniform full output law.
* The proposed doubling of the weight exponent fails on the 32 singleton coordinates. The proof uses the undoubled exponent. In the fiber count the output subset is fixed and the challenge mask varies.
* The support argument averages optional probabilities first. Prescribed positions have independent signs. The same 12 challenges across 512 positions prohibit multiplying per-position challenge probabilities.
* A negative test checks that two uniform marginals can cancel identically. A second diagnostic with only two independent source rows reaches 132 bits on the stated parameters. Treat this as a limitation of the method.

## Next mathematical target

On a fixed-root observation tree, certify the dimension and placement of the remaining randomness after disclosing only the offsets that the response actually uses. Start with T2 indices 34 through 225 and require surjectivity modulo the earlier observations, or exhibit a smaller sufficient projection. Then use the [compression test](../compression/argument.md) before conditioning on the remaining suffix. For roots with repeated or vanishing images, use their lower energy or an alternate joint bound. Simply counting covered blocks, or conditioning on all T0 values, fails to make this inference. Simultaneous control of L3 position energies, partial openings and the high-plane budget remains a separate task.
