# An L4 retry bound without a correlation test

[Derivation of the nonce bound](retries.md) · [Joint integration](joint.md) · [Quotient masks and endpoint faces](faces.md) · [Reproduction and sources](review.md)

Private research note, 16 December 2026. The direct fp32 dense profile for 30 variables remains [73,231 bytes](../refs.md). This analysis uses the scheduled 4,096 attempts. All tests below classify histories in the proof of the estimate. They change no witness, verifier, challenge, byte or nonce limit.

## What holds at an arbitrary legal L4 input

Let $E$ be the squared Euclidean norm of the physical input. On the [pinned layout and filtered challenge assumptions](retries.md), including the earlier computer-assisted covariance estimate, the probability of exhausting all L4 attempts is at most
$$
 \min\{1,\exp(t(E-24980000))\},\qquad 0\le t\le 0.000163 .
$$
This bound at a fixed prefix needs no independence of the witness rows and no upper bound on the off-diagonal Gram norm. It allows arbitrary earlier choices of the suffix bits. The proof estimates the eighth challenge separately and uses the exponential inequality [checked in Lean](Envelope.lean). It gives no useful pointwise upper bound above the displayed energy threshold.

## Integrating over a restricted family

Use the [56-entry root placement](../placement/argument.md#honest-inputs), either [earlier setup test](../seven/setup.md), one group, one chunk, direct folds, the zero ordinary point and a fixed root before setup. The honest law uses an ideal paged SHAKE stream with repeated addresses, fresh ideal labels, the unfiltered laws through L3 and the stated filtered law at L4. This includes particular rank-one and higher-rank roots. Other arbitrary rank-one, dense or setup-adaptive roots need their own argument.

Let $W$ be the weighted unwrapped energy of the selected L3 response, before splitting its two base-32 digits. On the [common setup fiber](joint.md#one-map-for-all-the-images) take independent output coordinates of the 96 image polynomials, prioritizing weight two. Let $J$ be the others. For a centered field scalar $y$, let $d(y)$ be the sum of its seven base-32 digit squares. Define
$$
 D=\sum_{j\in J} w_j,\qquad
 B=\max\{0,\sum_{j\in J}w_j(d(y_j)-514.5)\}\le1025.5D .
$$

For any **one preselected line** below the [rational certificate](universal.json) bounds the joint probability of selecting an L3 response, satisfying
$$
 .000989 W+B\le b,
$$
and exhausting L4. Each entry $k$ means a strict bound of $2^{-k}$ including the class event. The two rightmost columns are sufficient weighted omissions from the worst-case inequality for $B$. The raw cutoff uses $B=0$.

| $b$ | Exponent $k$ | Maximum $W$ if $B=0$ | $D$ at $W=996,000,000$ | $D$ at $W=1,100,000,000$ |
|---:|---:|---:|---:|---:|
| 985,044 | 178 | 996,000,000 | 0 | outside |
| 1,087,900 | 174 | 1,100,000,000 | 100 | 0 |
| 1,100,000 | 172 | 1,112,234,580 | 112 | 11 |
| 1,105,000 | 171 | 1,117,290,192 | 116 | 16 |
| 1,110,000 | 170 | 1,122,345,803 | 121 | 21 |

For example, at $W\le1.1$ billion the last line allows $B\le22,100$. It works even with much larger $D$ if the omitted outputs themselves are inexpensive. At $D=0$ the second line costs at most $0.034114\cdot 2^{-170}$ and the weaker last line is unnecessary. These are joint bounds over the setup and honest randomness. No division by a class probability is justified.

Two earlier results can be added within the stated budgets. The [L3 histogram test](../joint/admission.md) pays $2^{-237}$ for exhaustion **on that test**. The [L3 support Gram test](../joint/argument.md) $D_0+25F_3+300L_3\le1.1$ billion pays $2^{-200}$ for exceeding 1.1 billion on passing supports, by the [all-attempt calculation](../rank/bands.md). Consequently the second line also bounds the union of those two exceptional events and L4 exhaustion with $D=0$ on passing L3 supports. The last line allows $D\le21$ there. The calculation reserves both charges throughout. The Gram test in this optional corollary is at L3.

## What remains

The [earlier 65-bit calculation](../coupling/argument.md#charging-image-dependence) at 1.1 billion used four separate ranks for 48 images before A2 and a correlation assumption at L4. The new statement uses one different rank on 96 images **after** A2, and the exact ideal sampler. The two rank hypotheses cannot be interchanged. The improved exponents compare sufficient estimates, without showing a change in the actual probability of failure.

We have no bound yet on the probability that the corrected energy budget fails for the family. The raw energy, the shared image rank and the actual omitted digit costs can be strongly dependent. Nor do we have a histogram or earlier success theorem for arbitrary roots. In particular the [six-block calculation](../rawjoint/raw.md) showing large preselection energy does not certify either the corrected budget or its failure. The per-history argument sought in [Appendix K](https://eprint.iacr.org/2026/1983.pdf#page=171), later folds and overall honest completeness remain open.

The most useful next calculation is the rank increment of the full image map and of its weight-two rows modulo the measured observations, first on the six-block family. The [two rank differences](joint.md#one-map-for-all-the-images) suffice. If ranks are poor, evaluate the actual signed excess before trying to prove a uniform rank theorem.
