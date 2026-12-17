# Checks, provenance and open obligations

From the private research directory run

    bash single/replay.sh

The [full log](replay.log) includes the earlier independent Rust packing replay, 102 previous tests and [15 new Python tests](test_single.py). The new tests include full enumeration of a small conditional parity law, a small antipodal sumset check, direct two-site Fourier characters, a separate 74-digit evaluation of the residue bound, the signed Gram implementation, variance under restriction and two inputs with matched energy.

The [new Lean file](Single.lean) checks seven parts under their stated hypotheses. They cover the digit inequality, a counting inequality, exponent accounting, cancellation modulo 32, the exponential overshoot, residual arithmetic and the Gram budget. The run used Lean 4.36.0 with warnings treated as errors. Dependencies reported are subsets of propext, Classical.choice and Quot.sound. The induction on sumsets, Fourier covariance argument, probability transfers, correspondence with the implementation and completeness theorem are not fully mechanized. The [early exploration](estimate.py) is excluded from the proof. The [final program](proof.py) uses the prior deterministic search to choose some exponential parameters and checks every bound by rational arithmetic.

## Research inputs

* [Akita, 2026/1983](https://opencryptology.org/2026/1983/text) supplies the target, in particular [the average-history requirement](../refs/akita.pdf#page=73) and [the recursive model](../refs/akita.pdf#page=169). The [pinned repository revision](../refs.md) and actual [schedule](../witness/input/fp32_dense.aks) supply the numerical parameters. The proof depends on the [earlier covariance estimate](../proof.md), [single-anchor Fourier calculation](../rank/argument.md) and [shared-setup comparison](../placement/argument.md) where used.
* [IACR Graphify](graph.json) led to [Lova, 2024/1964](https://eprint.iacr.org/2024/1964), [page 19 of the frozen PDF](http://192.168.1.112:8765/v1/papers/2024/1964/pdf?snapshot=f166a33b45060d8e559ddfd8740d26ccf5b6b12dbff6cecbe00c4bc0b897b23b#page=19). The PDF hash was verified before [page extraction](lova19.txt). Lova counts active coordinates under a Bernoulli law. Here each challenge has fixed weight, and the same signed mask is used at many positions. We instead count its signed overlaps. No probability estimate from Lova is imported.
* Claude Fable 5.2 was explicitly invited to use its IACR skill with Graphify. An [initial open-ended request](one.txt) stalled and was stopped. A [focused second request](variance.txt) received a [mathematical response](variance-response.txt). It flagged the term at frequency 16, the high mean of the modulo-16 upper bound and masks with gap one. The argument charges $1/341^2$, uses the proxy only for overshoot, and counts signed runs down to gap one. The proof relies on the derivation and numerical checks. The reply did not establish a separate Graphify search by Claude.

## Missing probability mass

For the [earlier sparse family](../placement/argument.md) the stronger $U$ tail follows with the previously charged setup and compression exceptions. The remaining problem even there is the mass of large $T+H+P+C_{\rm bin}$ or of failed correlation tests. The $U+T$ estimates require a joint-image condition that is still open for that family. For general fixed roots the supply of fresh digits, the residual and the exceptional-path mass are all open.

One useful next step is to compute a simultaneous tail for $T+H+P$ on the earlier placement family using a less revealing setup measurement. Revealing all of the first 32 large setup entries fixes one whole A3 row. Keeping that disclosure and simply appealing to full T3 uniformity would be invalid. When no fresh row exists, a different argument for low-entropy sources is needed. The zero root is a trivial case with no random T2 images. The [exceptional prefix](../reachability/prefix.md) shows why a single guarantee conditional on every reached history would be too strong.
