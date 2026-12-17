# A common conditional bound for the moved roots

[Overview](argument.md) · [Rank](rank.md) · [Derivation for fixed labels](../selectors/energy.md) · [Calculation](bounds_energy.py) · [Sixteen records](results.jsonl)

## Sufficient conditions

Fix the observations and assume the structural tests in [the rank argument](rank.md). Use the [same direct ideal experiment](../law/argument.md) with fresh L3 colex proposals, independent endpoints and the fixed schedule. For L4 retain the [retry assumptions](../fullrank/retries.md), including fresh attempts, independent uniform filtered masks given pool success, antipodal symmetry, accepted fraction at least $12/25$, covariance operator bound $31.02821/128$ and depletion probability at most $2^{-79}$ per attempt. These inputs require justification in any application to a different sampler.

Let $N$ be the number of high images kept, with $N\le150$. Require the following.

* All eight planes of each retained image occur once. Each of the 512 positions receives one to three fresh digit vectors. Each moving row, 6 through 11, contains at least 40. The 768 fixed coefficient tables pass the [affine test](../denseb/verify.py).
* Use [moments.cpp](moments.cpp) on the observed terms. Treat omitted high images as fixed. Use the actual means for the retained ones and both F spans as unknown binary inputs. Require the rejection histogram and its upper-tail tests to pass at $r\le0.650$, the Gram mean bound $h\le1,205,000,000$ and variance bound $v\le205,000,000,000,000$.

The conclusion is restricted to the classes meeting these conditions. The calculation here uses zero uncovered positions. The code's exploratory branch for uncovered positions plays no part in this result.

## Changes from the fixed-label calculation

The [actual-pair reduction](rank.md#moving-rows-and-the-actual-b2-pair) pays the rank exception once. For energy calculations fix the proposed pair and use the density bound $\delta=q/(q-99\cdot19200)$ for at most $150\cdot128$ independent high words. The binary F inputs need only the deterministic energy allowance. The larger joint comparison cost for random binary planes was used only in the rank proof.

For the [raw score moments](../denseb/energy.md) put $n=8N$. The trace variance contribution is at most $\lceil n\cdot31^2\cdot1352\cdot1513/4\rceil$. The off-diagonal term uses the actual occupancy, first and second F spans, stripe energies and exact colex inclusion probabilities. The [Gram code](../denseb/bounds.py) returns a separate sign contribution. No fixed pattern of missing $S_2$ rows is needed. Require the computed bounds for $h,v$ above.

Use the [position-by-position proposal bound](../selectors/energy.md#the-probability-of-selecting-a-proposal). The exact integer tail tables are upper bounds for one to three fresh planes. The histogram routine charges $\delta(512\cdot2^{-42}+e^{-20})$ for overflow and excessive rejection. The 4,096 L3 tries then exhaust with probability at most $0.65^{4096}<2^{-512}$. Summing the first-hit probabilities bounds unnormalized nonnegative moments by their one-draw analogues times $p=\delta/(1-r)\le1001/350$. This avoids assuming the accepted proposal has the unconditioned law.

The six moving affine tests use 40 distinct positions each and cost at most $\delta\,1536^2q^2/16^{40}$. Let $W$ be the weighted raw response score, $P$ the new partial-opening score, $m$ its actual conditional mean and $c=12/(11\cdot1024)$. The L3 endpoint remains fresh when the proposal is selected. The [centering argument](../selectors/energy.md#raw-energy-and-partial-openings-in-the-same-inequality) gives on the retained event $G$
$$
 \mathbb E[1_G(c(W-h)_++P-m)^2]\le c^2 p v+176196389,\qquad m\le1382978.
$$
The mixed term is zero by conditioning on the history immediately before drawing the endpoint.

Let $X=(1+12/1024)U+T$ for low-plane score $U$ and new image-digit score $T$. The [single-mask estimate](../single/argument.md) applies at all 512 positions, since each has fresh input and no two use the same digit. Integrate the 96 image scores on the passing rank event before dropping the indicator. With tilt $8/5$ and margin 430,000, the [existing exponential estimate](../selectors/energy.md#completing-the-two-fold-bound) gives the second row below. For the other retained cases $X\le20984545+430000$. The L4 input score is at most $49152+X+cW+P$. If it exceeds 24,900,000 then $c(W-h)_++P-m>769500$. This is a sufficient analytical threshold. No extra test is made by either party.

| Source of exceptional mass | Conservative allowance in parts per million |
|---|---:|
| Raw and partial terms, using the centered square | 1,422 |
| Response planes and images | 63 |
| L4 retry exhaustion below the threshold | 3 |
| Rank, affine, histogram and L3 exhaustion combined | 1 |
| Total | 1,489 |

This gives **at least 99.8511%** conditional probability of full B2 and A3 rank and both L3 and L4 nonce successes together. The [Lean arithmetic](Placement.lean) uses deliberately rounded component bounds. The [independent decimal check](tests.py) recomputes the unrounded final probability for every passing draw. No probability for satisfying the hypotheses is included.
