# L3 without a separate compression test

The last four image estimates no longer require a rank test on early responses or openings. The proof uses the **255 high coefficients of the last ordinary B1 compression product** already encoded at offset 25 of block 29. It keeps the [73,231-byte schedule](../refs/schedule-catalog.tsv#L94), the retry rule, the verifier and every shared setup address unchanged.

## Claim

Fix an admitted root and ordinary query independently of the [ideal setup and proposals](../overlap/argument.md#statement-and-scope) for the direct 30-variable fp32 profile. Retain three [root conditions](../partialrank/rows.md#inputs-and-events).

1. Every row of the root digit matrix $M$ is active and there is an active column in 43 through 169.
2. The columns from 1,408 to 2,559 span the column image in each of the two field factors. The repairs in the two fields may differ.
3. The sum of the two root rank deficits is at most 42.

Let $J$ mean reaching L3 and $H$ mean exhausting all 4,096 L3 coefficient attempts. Of the 57 early rows with indices 0 and 4 through 59, mark a row when it contains the full six-digit packet of any active root column. This test uses just $M$. Under the conditions above the following are upper bounds on $\Pr[J\land H]$.

| Additional information about the root | Joint bound |
|---|---:|
| All 57 rows marked | **0.9116%** |
| At most one unmarked | 0.9353% |
| At most two unmarked | **0.9691%** |
| At most three unmarked | 1.0192% |
| None | **3.6522%** |

The [earlier table](../pairedlaw/README.md#what-an-input-has-to-satisfy) had an additive $1.009p$ for the chance of missing every compression route. Here the numbers apply even if $p=1$. The last line uses [the guaranteed 24 marked rows in the tail](../pairedlaw/witness.md#one-active-column-suffices). None of the bounds estimates the conditional probability given arrival, total proof failure, or the probability for a fixed deterministic setup seed.

## Why the same prices work

* [Rank on the restricted addresses](rank.md). We omit at most one common raw image across the two field factors. By avoiding 25 columns we can predict all necessary observation maps before measuring A0, D0 and the binary stages. The tightest output leaves 114 usable addresses against a span of at most 98 positions per sign. Every remaining constraint on the last product has Hankel rank at most 61 outside a small exception.
* [Mixing with dependent observations](mixing.md). Fix the reductions and expose the other products. The last high part is uniform on an affine space that can depend on the same setup entry that multiplies it. Counting all possible Fourier frequencies and bounding the number on each individual fiber separately gives an averaged total variation below $2^{-128}$ per half output on good fibers. The [overlap argument](mixing.md#charging-a-distance-without-changing-a-price) puts the eight comparisons on a common weighted measure.
* [Probability ledger](bounds.log). The [first 296 comparisons](../partialrank/products.md#the-first-296-comparisons) and the [moment comparisons](../earlyspan/rank.md#the-two-moment-comparisons) are unchanged. Retain five ordinary B0 tests, the 40 response lists, six late outputs, the row tests and $57/2^{128}$ for vanishing marked rows. The common deletion, large-rank and overlap losses are below $2^{-168436}$, $2^{-157}$ and $2^{-125}$ respectively before selection. With the earlier $2^{-121}$ allowance, all these terms together after the 1.009 transfer cost less than $2^{-119}$. They fit the existing $2^{-30}$ line. The separate opening, search, mixed-moment and cutoff terms remain in the [previous price calculation](../pairedlaw/kernel.md#keeping-whole-blocks-together). Read the five bounds from its [half-output enumeration](../pairedlaw/profiles.log).

## A family missed by the earlier test on every draw

For each $0\le k\le21$ put one in root row $i$ at column $1536+\max(0,i-k)$. For each $0\le x<36$ choose
$$
 j_x=\begin{cases}90+2x&1\le x\le10,\\96+2(x\bmod3)&\text{otherwise},\end{cases}
 \qquad c_x=(256x+j_x)/6 .
$$
Put one in row 1,023 at each $c_x$. Leave everything else zero. These constants are admissible radix-128 digits and the root rank is $1024-k$ in each field. The first $k+1$ rows coincide, all other rows have their own tail column, and the extra columns lie in the tail span. All 60 rows contain a marked packet. Even the most crowded root column has at most 22 masks of magnitude at most two, so the L0 coefficient test always passes.

Early rows 1 through 10 each have a single nonzero slot at $j_x$ with the mask of root row 1,023. All are units by shortness. These ten distinct columns lie in the old target set $64+[27,47)$ and outside its correction region. Each of these rows is zero on that region. Adding the target set to the region increases the rank by at least ten per sign, even with all five complete opening rows present. Indeed the ten independent rows lie in the kernel of restriction from the larger row space. The [old test](../lateonly/argument.md#tests-before-observing-the-setup) therefore has $t\ge24$ against a maximum of 18. The old missed-route probability is one. The new bound is 0.9116% for every fixed ordinary query.

One can also replace the entry at $c_0$ by $X$ to require a genuinely polynomial repair. The low response is a signed shift of a single mask, the ten pivots are unchanged and the extra column is still spanned in each factor. The tail entries are constant polynomials so no simultaneous coefficientwise scalar identity can supply $X$. This variant follows algebraically. The physical checks below use the constant examples.

## Verification and limitations

Run `bash quotientmix/replay.sh` from the private research archive with Lean 4.36 and a built Mathlib package tree. Set `MATHLIB_PACKAGES` if necessary.

* [Seventeen supporting Lean theorems](QuotientMix.lean) and [axiom report](axioms.log) cover the common support argument, Fourier sums, adaptive restriction, overlap and arithmetic. The Hankel dimension argument, wiring to the protocol, Parseval application and full probability reduction are written mathematics. The ArkLib library sweep is separate.
* [Exact checks](bounds.py) count addresses and bits and verify the integer margins. [Small controls](controls.log) include all 4,096 pairs of binary matrices of shape $3\times 2$ and 65,536 pairs of shape $4\times 2$, 775 pivot tests and an adaptive affine example on 125 seeds. Allowing the revealed coset and direction to depend on the seed raises mean variation from $4/125$ to $84/625$ there. The adaptive bound still holds.
* [The generator](example.py) checks all 22 root ranks. [Three reconstructions](history.log) use the pinned masks, setup and points at ranks 1,024, 1,014 and 1,003. The [C++ check](physical.cpp) tests the ten pivots in both signs and isolates the response of each target to eight artificial high-word changes at fixed reduction. These changes check the encoding and do not assert reachability of a chosen change on the actual tape.

Remaining problems include roots without the stated tail span or rank, the accepted L3 witness distribution, L4 and the concrete seeded implementation. The next place to reduce the rank requirement is the [mixed-character comparison](../partialrank/rows.md#rank-tests), where the current uniform density charge already fails at combined deficit 43.

## IACR Graphify and related work

The [search record](graph.json) preserves five verified PDF digests, query text and snapshot page links. Two useful distinctions were the role of ideal structure and the need to track when leakage is measured.

* [Leftover Hash Lemma(s) Over Cyclotomic Rings](https://eprint.iacr.org/2025/1080), [page 7](http://192.168.1.112:8765/v1/papers/2025/1080/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=7), suggested separating the invertibility of differences from the leakage cost. Its independent hash setup would require additional justification here. The adaptive Fourier comparison supplies that step.
* [Middle-Products of Skew Polynomials and Learning with Errors](https://eprint.iacr.org/2023/1901), [Lemma 6 on page 13](http://192.168.1.112:8765/v1/papers/2023/1901/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=13), suggested isolating one invertible contribution in a product. Here one nonzero packed difference in the ordinary negacyclic ring suffices.
* [On Differential Privacy and Adaptive Data Analysis with Bounded Space](https://eprint.iacr.org/2023/171), [page 34](http://192.168.1.112:8765/v1/papers/2023/171/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=34), motivated testing conditional sources. The conditional hash independence in that comparison is unavailable on the shared tape.
* [Dwivedi and Grinberg, On the rank of Hankel matrices over finite fields](https://arxiv.org/abs/2109.05415), gives the exact $q^{2r}$ count used twice here. The earlier loose recurrence count would miss the tight rank margin.
