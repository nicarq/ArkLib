# L3 charge with the new comparisons

On the [fixed one-proposal experiment](../historymass/README.md#experiment) the bound on the probability that the honest prover exhausts L3 is now
$$
 \Pr[H_3]\le 0.003899687+\mathcal L_T+\Delta_{104}+\mathbb E[1_{R_2}D].
$$
This leaves 100,313 parts per billion for the last three terms under the 0.004 diagnostic. All three costs still need estimates on the actual law. Use the [previous definitions](../residualrank/README.md#charging-the-comparisons) with the miss indicator for each of the 36 window positions updated to require failure of all the following additional tests. Keep the earlier tests and apply the new ones only to the remaining cases. Break ties using a fixed order on the rows, sets and field elements.

| Test | Family included, per physical output and nonzero character | Upper bound for the mean absolute bias |
|---|---|---:|
| [Paired](../paired/README.md) | Four or five groups of words with a fixed sign | $2^{-138}+2^{-148}$ |
| [Monomials](../monomial/README.md) | Up to four halves on a line, or the list estimate at eight ranks | $2^{-197}+8\cdot 2^{-1568}$ |
| [Five halves](../five/five.md) | Two interiors and one endpoint moving by monomials | $2^{-133}$ |
| [Mixed directions](README.md) | Six groups on a whole interior, at most 49 choices | $2^{-129}$ |
| [Ordinary scalar directions](bounds.log) | Four or five groups on 512 positions, or seven on a whole interior | $2^{-169}+2^{-107}+2^{-132}$ |

For the 512-position tests choose one of nine rows, one of the ten [dyadic splits](../residualrank/split.md#every-nonzero-endpoint-increment) and either index class. At each position use one of the two siblings if both are available. This costs at most $180\cdot2^{512}$ choices at either order. For the seven-group test use all 2,048 words of one of seven interiors. For every test the stated section and exposure conditions must hold. Additional rows that are fixed during the comparison contribute a phase that disappears in absolute value. All such choices use the previously observed linear maps. Restrictions imposed by other tests or by first success cannot replace the uniform affine law in the local calculation.

Add the five entries on the right to the old $2\cdot2^{-131}+7\cdot2^{-124}$. Multiply this sum by the [weighted Fourier mass](../frequencies/README.md), including the ten physical outputs and early selection. This replaces the old four-ppb estimate on the same positions. The combined cost is at most $188212\cdot10^{-15}$ in probability units. Retain the old $2^{-76},2^{-159},2^{-91}$ allowances and the previous retry and reference costs. [The calculation](price.py) uses exact rational arithmetic until the last rounding. [The resulting margin](price.log) still admits 8,006 ppb of the [pooled raw excess](../residualrank/response.md) if both other charges vanish.

These tests concern honest rejection. The [planning profile](../refs/schedule-catalog.tsv#L94) stays at 73,231 bytes. The distribution reaching later levels still needs its own analysis.
