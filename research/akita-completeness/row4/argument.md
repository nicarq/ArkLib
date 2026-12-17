# Ten rows at the original proof length

[Row 4 rank argument](rank.md) · [concentration estimates](concentration.md) · [arithmetic](bounds.json) · [verification limits](review.md)

This is a restricted average-case result toward the witness-distribution question in [Akita, Appendix K](https://opencryptology.org/2026/1983/text). It keeps the [73,231-byte profile](../refs.md) with no change in messages, setup, parameters, nonce selection or verifier. The general completeness problem remains open.

## Scope and claim

Use the [same 56-entry family](../placement/argument.md#honest-inputs), either [placement test](../seven/setup.md) and a zero ordinary opening. Fix signs and eligible locations before setup. The example putting all entries in any one of the 306 eligible blocks is included. Work with the 30-variable fp32 dense schedule, one group, one chunk, direct folds and the [ideal scalar and fresh-label assumptions](../carry/argument.md). Matrix reads use the same setup whenever addresses agree. The result is a written argument with verified arithmetic and finite lemmas. It does not assert a law for a deterministic deployed seed, a distribution conditional on a particular successful transcript, or coverage of arbitrary honest witnesses.

Number S3 rows from zero and define
$$
 X_I=U+\sum_{i\in I}(T_i+P_i).
$$
Here $U$ is the weighted low digit plane of the entire selected L3 response, $T_i$ the energy of the digits of eight A3 images and $P_i$ the energy of a partial at the common point. These are contributions to the L4 input. Use $I_8=\{0,5,6,7,8,9,10,11\}$, $I_9=I_8\cup\{3\}$ and $I_{10}=I_9\cup\{4\}$.

| Joint event with L3 selection | Candidate factor | Upper bound | Millionths of $2^{-170}$, rounded up |
|---|---:|---:|---:|
| $X_{I_{10}}>21,940,000$ | 4,096 | $2^{-175}$ | 17,011 |
| Histogram condition and $X_{I_{10}}>21,910,000$ | 26 | $2^{-176}$ | 7,895 |
| $X_{I_9}>20,780,000$ | 4,096 | $2^{-174}$ | 59,791 |
| $X_{I_8}>19,690,000$ | 4,096 | $2^{-175}$ | 18,814 |

The [histogram condition](../joint/admission.md) supplies its own lower bound on per-trial success. No such claim is used in the other three estimates. These are joint upper tails before normalization. For example, the first line does not by itself bound the probability that the prover exhausts its trials at L3 or L4.

## Why this extends the calculation

Row 4 intersects the two compression layers of S2. Its inputs require both the slices and the opening commitment on the same setup. In the [new observation argument](rank.md) the common odd slots can randomize the extra observation except where a direct observation suffices or an explicit exception is charged. The proof for upper output pairs keeps one small CRT component of the dual and carries the dimension of the missing one through big-slot interpolation. The [new concentration bound](concentration.md) separates the uniform contribution from the chi-square error, prices that error using smaller groups on rare labels, and tightens the low-plane remainder. The numbers for eight and nine rows use exactly the same procedure restricted to smaller sets. The preceding [nine-row calculation](../midrows/argument.md) gave 21,010,000 and 19,750,000 at the same respective bit guarantees.

## Integration order and costs

Use the [observable substitutions and the corrected uniform row-8 cap](../zrows/energy.md) in the earlier six-row argument. Evaluate the new mask and image rank exceptions on the uniform marginal of the auxiliary experiment before exponential weighting. The rank test on each side is the necessary identity or the mask test from [the rank argument](rank.md). Keep the relevant indicators through the previous integrations, dropping unrelated ones under the nonnegative expectations. Earlier row-9, 11, 10 and 8 integrations fix S2, the required S1 and T1 data, L2 coins and the A3 pair being integrated. The later variations for rows 6 and 7 use only big addresses at least 256. The new tests need no values of the T2 seeds away from those retained data. The bottom-axis test used for the direct exception depends on the translations and the endpoint, as detailed [here](concentration.md#pricing-the-bottom-failures).

For each of the four A3 pair comparisons, include the corresponding two images of each added row at tilt $100t/x$, with $x$ the [pair weight](../seven/energy.md#weights-and-arithmetic) in percent. In every comparison include all added partials at tilt $t$. They remain fixed during those earlier integrals. Integrate the lower pair images first and then substitute the odd-slot outputs. Reverse those steps for the upper pairs. For the comparisons without images use only the odd-slot substitution. The partial moment on the resulting marginal is common to the comparisons, so the weights summing to one charge it once. This gives image multiplier $M_{2n}(100t/x)^{4x/100}$ and adds $9n\cdot115248$ to the nominal energy for $n=2,3,4$. All reference digit comparisons take place within this order. There is no claim of fresh setup at a repeated address.

The [rational calculation](ten.py) uses 19 challenge bands with two tilts per band as in [the common band argument](../trio/argument.md#a-common-challenge-band). The ten endpoint classes are determined before the L3 candidate. On regular points with the three five-round side tests passing, use four strong side bounds if the row-8 strong test passes and three with the scalar row-8 bound otherwise. Split each by the three row-11 tests at costs of 0, 84 and 142 bits. Use the larger of that exponent and the side exponent of 0 or 60. If a five-round test fails use three weak bounds and both scalar estimates at mass $2^{-122}$. Add two branches for row-8 scalar failure at $2^{-154}$, with three strong or three weak bounds and row 11 scalar. A single lost axis gives the tenth class at $2^{-123}$. All regular scalar failures of row 11 are charged directly. Weak tests needed for rows 6, 7 and 10, and the other earlier endpoint charges, remain in place.

For a uniform conditional exponential bound $v$ on a class and band with mass allowances $m,b$, the [restricted likelihood calculation](../nine/arithmetic.md#selection-and-change-of-measure) charges
$$
 1.009\,mb\,N \min(1,(2^{24}v^{11})^{1/12},(64v^9)^{1/10}).
$$
Here $N$ is 4,096 or 26 as above. This uses the uniform mass allowances at each earlier setup and the integrated score estimates. It does not assume independence of two endpoint tests. The pre-candidate setup exceptions after likelihood transfer cost below $2^{-182}$ and the separate endpoint exceptions below $2^{-178}$. These are included once in each result.

## Remaining energy

Use the earlier ceiling 24,950,000 and allowances 1,300,000 for the high plane and 49,152 for binary data. The reference grid mean for one additional row is $9\cdot115248=1,037,232$.

| Estimate | Rows still needed | Available | Reference mean | Deficit |
|---|---|---:|---:|---:|
| Previous nine | 1, 2, 4 | 2,590,848 | 3,111,696 | 520,848 |
| Revised eight | 1, 2, 3, 4 | 3,910,848 | 4,148,928 | 238,080 |
| Revised nine | 1, 2, 4 | 2,820,848 | 3,111,696 | 290,848 |
| Ten | 1, 2 | 1,660,848 | 2,074,464 | 413,616 |

The ten-row estimate closes a dependence question and saves 107,232 against the old nine-row deficit. With the new estimates, adding row 4 by itself costs 1,160,000, or 122,768 more than its reference mean. This makes a joint concentration improvement important. The grid is a comparison law. Its mean gives no lower bound on actual failure probability.

For sensitivity only, assume the earlier [weighted remaining-moment condition](../nine/eight.md#an-explicit-sufficient-condition) for the other 18 terms with $v_0=2,074,464$ and $2^\ell M_{18}(ct)^{1/c}$ in each of 190 cases. Also assume the stated high-plane bound, the [L4 correlation test and sampler conditions](../single/admission.md). The table includes earlier retry allowances. None of those additional assumptions is established by this calculation.

| Candidate factor | High plane | $c$ | $\ell$ | Bits with retry allowances |
|---:|---:|---:|---:|---:|
| 26 | 1,300,000 | 1 | 0 | 98 |
| 26 | 950,000 | 1 | 0 | 167 |
| 26 | 900,000 | 1 | 0 | 173 |
| 26 | 800,000 | 2 | 2 | 173 |
| 4,096 | 900,000 | 1 | 0 | 169 |
| 4,096 | 850,000 | 1 | 0 | 173 |
| 4,096 | 800,000 | 2 | 0 | 173 |

The next useful calculation is to bound the high-plane energy jointly with the existing low plane, without imposing an extra prover gate. A bound averaged over the ideal setup must control rare high-energy histories. For rows 1 and 2 the intervals intersect the ordinary quotients. Holding only reduced products no longer fixes the inputs. Both that extension and arbitrary honest root witnesses remain open.
