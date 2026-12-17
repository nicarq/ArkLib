# L3 bounds at the original proof size

The largest conditional upper bound on the same 13 saved inputs dropped from **2.6439% to 0.8925%**. Each improved. The [73,231-byte schedule](../refs/schedule-catalog.tsv#L94), proof messages, verifier, acceptance thresholds and nonce limits are unchanged.

The main result for arbitrary inputs is a [sufficient condition using two column costs at a time](pairs.md). To put this L3 event below or at 1% for each fixed root and query, it would suffice to control the mean of a combined cost and the variance of the fixed cost over the earlier folds. [PairBudget.sufficientUnits](PairBudget.lean) proves the implication given these two bounds and the conditional price inequality. Both moment estimates remain open. A [second route](averaging.md) uses products of up to six costs if the variance target is too restrictive.

## Meaning of the numbers

Fix an admitted honest root and ordinary query independently of the setup and coins. Freeze a reached history immediately before the L2 nonce search, including the physical input and its actual setup images. Under the [ideal experiment](../residue/argument.md#statement), each number bounds the probability of **reaching L3 and exhausting all 4,096 coefficient attempts there**, conditional on that earlier history. This includes the L2 support and sign draws, selection of the first passing proposal, the common opening point and later L3 attempts.

These are calculations on 13 prefixes of a shared reference tape. They do not estimate an overall failure probability. The bounds can be trivial on other prefixes. The local choice rule and polynomial were developed on these examples.

| Saved input | [Previous](../powers/results.tsv) | [Tighter bound](results.tsv) | [Local choice](six.tsv) | [Degree six](six.tsv) |
|---|---:|---:|---:|---:|
| signed | 0.3448% | 0.2684% | 0.2686% | 0.5999% |
| dense | 1.1351% | 0.6261% | 0.6270% | 0.9722% |
| single | 0.0933% | 0.0403% | 0.1391% | 0.3957% |
| left | 0.2292% | 0.1856% | 0.2089% | 0.4640% |
| right | 0.1732% | 0.1122% | 0.1688% | 0.5195% |
| zero | 0.1944% | 0.1544% | 0.1545% | 0.9538% |
| scatter6 | 2.6439% | 0.8670% | 0.8676% | 0.9747% |
| scatter56 | 2.2945% | 0.8171% | 0.8171% | 0.8301% |
| constant | 2.4075% | 0.8551% | 0.8555% | 0.8877% |
| alternating | 2.4759% | 0.8862% | 0.8874% | 0.9570% |
| field | 2.4896% | 0.8925% | 0.8939% | 0.9743% |
| scatterRankOne | 1.1361% | 0.7139% | 0.7140% | 0.7518% |
| scatterEdge | 0.1640% | 0.1001% | 0.1774% | 0.3751% |

The tighter rule chooses the collection of prices after reading the whole prefix. The local rule chooses each price from the data for that column alone. The last column replaces the local rule's fraction with a polynomial so it can be averaged over the earlier folds. All values round upward to whole parts per million.

## What changed

* The [middle-digit calculation](argument.md#splitting-the-middle-digit) separates its first Fourier harmonic from an exactly bounded remainder. Three pairings suffice for the first harmonic's fourth moment. Its negative mean and a signed third moment reduce the center on the six-block case.
* [Mixed moments](argument.md#mixed-moments-with-the-low-pair) keep the shared masks and the dependence between the low and middle digits. They cover rank-deficient inputs and even coincident rows, with bounds that depend on the input.
* The [raw energy estimate](argument.md#raw-fourth-moment-from-rotations) uses a common rotation and signed cycle products. This improves the estimates on the inputs where direct energy bounds are more useful.
* The [degree-six polynomial](averaging.md#a-polynomial-with-no-singularity) turns a ratio involving 512 columns into a sum of terms involving up to six. The [verification notes](checks.md) distinguish the 34 Lean lemmas from the written probability argument and numerical checks. They also record the IACR Graphify leads and the [replay](replay.sh).

## Remaining gap

For each fixed admitted root, the [mean and variance](pairs.md#target-for-the-earlier-folds) are taken over the earlier random folds and setup given that the L2 search was reached. Each [saved input](pairs.tsv) supplies one observation. The next target is to separate repeated column indices, overlapping response pairs and setup collisions in the variance while retaining their dependence. L4 and later folds, and the other stopping events, also remain open.
