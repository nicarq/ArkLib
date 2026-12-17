# A ninth row at unchanged proof length

[Slice and image proof](rank.md) · [partial openings](carries.md) · [arithmetic](bounds.json) · [verification](review.md)

## Statement

Keep the [same fixed family and ideal model](../zrows/argument.md). This is the direct 30-variable fp32 dense schedule at [73,231 bytes](../refs.md), with one group, one chunk, a zero ordinary opening, and 56 signed entries at the prescribed positions. Use either [placement test](../seven/setup.md) and a fixed assignment and signs before setup. This includes all 306 choices that place the entries in a single eligible block. No additional placement restriction enters here. The calculation averages over a shared ideal setup and fresh ideal labels with the original first-passing rule. It gives no guarantee for an arbitrary honest root or a particular deterministic deployed seed.

For a set of zero-based S3 row indices $I$, put
$$
 X_I=U+\sum_{i\in I}(T_i+P_i).
$$
Here $U$ is the weighted low digit plane of the entire selected L3 response. $T_i$ counts the weighted digit energy of the eight A3 images of row $i$ and $P_i$ counts that of its partial opening. Denote $\{0,5,6,7,8,9,10,11\}$ by $I_8$ and $I_8\cup\{3\}$ by $I_9$.

| Joint event | Upper bound | Millionths of $2^{-170}$ |
|---|---:|---:|
| L3 selects and $X_{I_9}>21,010,000$ | $2^{-174}$ | 41,021 |
| L3 selects, the [histogram test](../joint/admission.md) holds and $X_{I_9}>20,960,000$ | $2^{-175}$ | 25,415 |
| L3 selects and $X_{I_8}>19,750,000$ | $2^{-175}$ | 23,549 |

The [rational certificate](joint.py) includes the pre-candidate exceptions and the cost of early nonce selection. The first and third lines allow 4,096 response candidates. The middle line uses the earlier geometric bound of 26 for the histogram class. Each is an upper bound on joint mass before conditioning. These statements do not bound L3 exhaustion on arbitrary histories.

## Why row 3 is different

The earlier two response rows contain no S2 tail columns. Row 3 intersects the tail, but only over the 171 positions that carry the negative binary digits of the four reduced B1 images. The corrected positions are 512 through 682, inclusive, within the last S2 block. No other term of that tail is needed. The [slice proof](rank.md) uses odd slots of the existing tape to integrate out those images. When one cannot be integrated this way it is fixed under the source variations that remain.

The [carry proof](carries.md) uses four existing blocks of independent digits in the comparison. It finds input changes that affect only the desired output coordinate among a group of eight. This controls some endpoint cases where the earlier estimate paid the full deterministic maximum. The eight-row threshold improves by 80,000. The derivations preserve the actual witness, proof, verifier and sampling rule.

## Combining with the preceding six rows

Use the [corrected integration order and uniform row-8 cap](../zrows/energy.md). Do the original observable replacements, pay all exceptional tests before weighting and drop unneeded indicators in each nonnegative expectation. The two A3 images for each additional row in an image comparison have tilt $100t/x$ where $x$ is that comparison's weight in percent. Every comparison includes all new partials at tilt $t$. The old integrations fix S2, the L2 coins and the relevant A3 pair whenever its images occur. For rows 6 and 7 the compensations are above the A3 range. Thus the new factors are fixed in the earlier integrals.

The new exception tests can be retained through those steps. They depend on the earlier answers, the early setup through A3, S1, T1 and the new row inputs. In particular they do not require the actual T2 seeds beyond those answers. The earlier T2 directions preserve the specified raw prefix, $P,I$, S1, T1, S2 and the A3 pair being compared. Keep only the lower or upper rank test needed in an individual comparison. The necessary restricted-dual tests in [rank.md](rank.md) use only fixed inputs, coefficient rows and support sets, never any A3 output value. The mask tests use T1 digits. For rows 6 and 7, all new observations are preserved under the setup changes at addresses at least 256.

At the last marginal the two lower A3 pairs are handled on affine fibers first, then by integrating the B1 values for the partials. For either upper A3 pair, integrate the B1 values first and apply the new affine rank argument after this replacement. When only partials occur use just the B1 replacement. All give the same upper comparison law of the new inputs at a fixed endpoint. Its moment is therefore charged once when the Hölder weights sum to one. With $n=2,3$ new rows, the new image multiplier is $M_{2n}(100t/x)^{4x/100}$, and the extra nominal energy over six rows is $9n\cdot115248$. For $n=2$ the earlier edge rank test also suffices.

The [code](joint.py) cancels the exact rounded factors it replaces in the earlier positive expression. The new expression is then rounded upward. It uses the existing 19 bands, 14 endpoint cases and the [same likelihood transformation](../nine/arithmetic.md#selection-and-change-of-measure). The additional exceptional allowance $2^{-3500}$ covers the new masks and images. The earlier cap and seed charges remain. The total pre-candidate transfer is below $2^{-182}$ and the separate endpoint charge below $2^{-178}$.

## What remains

Take the ceiling $24,950,000$, high plane at most $1,300,000$ and binary cost at most $49,152$ for comparison.

| Bound used | Remaining rows | Available | Independent grid mean | Mean less available |
|---|---:|---:|---:|---:|
| Earlier eight | 4 | 3,770,848 | 4,148,928 | 378,080 |
| Revised eight | 4 | 3,850,848 | 4,148,928 | 298,080 |
| Nine | 3 | 2,590,848 | 3,111,696 | 520,848 |

The grid is a reference distribution. Its mean does not estimate the probability of an actual protocol failure. The nine-row proof resolves a specific dependence at a cost of 222,768 above the extra row's grid mean. The revised eight-row calculation has the smaller gap. It is worth keeping both bounds.

As a check, assume the earlier [weighted remaining-moment condition](../zrows/energy.md#what-is-still-needed) for $X_{I_9}$, the remaining 27 terms with $v_0=3,111,696$ and $M_{27}$, for all 266 cases. Also assume the indicated high plane, correlation condition and earlier sampler hypotheses. The following implications **require** those assumptions.

| Candidate factor | High plane | $c$ | Allowed factor | Bits including the earlier retry allowances |
|---:|---:|---:|---:|---:|
| 26 | 1,300,000 | 1 | 1 | 82 |
| 26 | 950,000 | 1 | 1 | 155 |
| 26 | 850,000 | 1 | 1 | 169 |
| 26 | 800,000 | 1 | 1 | 173 |
| 26 | 750,000 | 2 | 4 | 173 |
| 4,096 | 750,000 | 1 | 1 | 173 |
| 4,096 | 700,000 | 2 | 1 | 173 |

Factor 26 assumes the histogram class. Factor 4,096 covers reaching L4 and exhausting there. The first line demonstrates that this comparison alone does not settle the original budget. The unhandled rows are 1, 2 and 4. Row 4 introduces D1 and both compression layers. Rows 1 and 2 additionally require quotient information. A useful next step is to test how much the four-slice argument survives when D1 is held fixed and the full formal products are retained. The complete arbitrary-witness result and the later folds remain open.
