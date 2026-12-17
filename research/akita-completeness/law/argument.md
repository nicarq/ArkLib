# Image rank and selected raw energy on two conditional history families

[Shared setup and rank](rank.md) · [Response distribution](energy.md) · [Through L4](next.md) · [Independent checks](review.md)

Private research record, 16 December 2026. This calculation concerns the [30-variable direct fp32 dense schedule](../refs.md) and the honest-fold question in [Akita, Theorem 10.9 and Appendix K](https://eprint.iacr.org/2026/1983). It changes nothing in the 73,231-byte profile. No transmitted checks, additional retries, or new setup assumptions are proposed for the protocol.

## What we can now bound

Fix one of the two explicitly constructed early histories below. Randomize jointly over a remaining affine portion of the shared setup and fresh ideal coins. Let $G$ produce all 96 L3 inner images, each of 128 scalars. Its rank is measured on the remaining setup directions **after fixing all 300 L2 inner images and the two L2 compression inputs**. Let $A$ denote selecting a legal L3 response within the scheduled attempts, $W$ its weighted raw energy and $D$ the omitted image weight from [the earlier calculation](../fullrank/joint.md). Full rank implies $D=0$.

* In either family, the probability of failing the simultaneous image and compression rank test is less than $2^{-505}$. On the good event the two compression polynomials are independent uniform, and conditional on their realized values the 96 images are jointly uniform. This result allows a repeated earlier witness row. It uses no independence between rank and energy.
* At every threshold $w$, if $F(w)=\Pr(A,W\le w)$, then $F(w)-2^{-505}\le \Pr(A,W\le w,D=0)\le F(w)$. The same additive comparison applies to any event, including rejection patterns. This is a joint statement. Conditioning on a rare event can amplify an exceptional probability.
* [Finite upper bounds on the complement](results.json) give the following lower bounds on **selection and full image rank and energy within the indicated limit**. The two cases differ in the sign of one L1 challenge coefficient.

| Upper limit on $W$ | Repeated S2 rows 1 and 4 | Distinct active S2 rows |
|---:|---:|---:|
| 996,000,000 | 95.6924% | 95.4643% |
| 1,100,000,000 | 99.4095% | 99.3970% |
| 1,122,345,803 | 99.5413% | 99.5326% |

The last threshold is the integer part of $1110000/.000989$. It is a comparison with the [previous joint budget](../fullrank/argument.md), which averages over a different population. Its very small L4 failure bounds cannot be conditioned on these families.

A separate [two-fold calculation](next.md) gives a lower bound **above 99.3%** on the joint event of passing the L3 and L4 nonce tests, under the earlier L4 filtered-sampling and covariance assumptions. It uses an independent fresh position endpoint over the degree-four extension, shared by all twelve partials. It includes full image rank and the last raw cutoff in the success event. This is a research estimate for the specified conditional experiment. It does not establish a cryptographically negligible failure rate.

## Exactly which histories

Use the one-group, one-chunk, direct ideal experiment of the [earlier work](../placement/argument.md). The root has 56 signed-digit locations in six blocks, chosen before setup. The early challenges and opening selectors, plus many earlier setup values and affine constraints, are prescribed. The upper five A2 setup rows remain random at all allowed positions. Another 41 big slots vary subject to earlier linear measurements. This is a nonempty affine set of ideal setup outcomes. The construction deliberately creates zero regions and a sparse early history. Its probability in an ordinary independent setup draw can be extremely small. We have no lower bound of practical size on its frequency. It does not represent arbitrary honest roots, a typical setup or a production seed.

The ideal model uses a single flat tape of uniform field elements with repeated reads, fresh challenge labels and the scheduled colex stream. It uses the [pinned coefficient sampler interpretation](../fullrank/review.md#why-the-setup-comparison-is-exact-here). We take direct evaluation coins through the S2 selector as specified. At L3 use fresh independent endpoint and proposal tapes before any further success conditions. Only the nonce tests are counted. Other protocol checks, setup-adaptive requests, concrete hash seeds and the rest of the recursion are outside this experiment.

## What the experiments tell us

A separate [predeclared experiment](design.md) holds the low setup at its original solution and samples the high image coordinates. This is a more restricted setup law. Among [1,024 repeated](repeated.csv) and [1,024 distinct](distinct.csv) histories, five required a second proposal and none required a third. The maximum selected $W$ was 978,825,972. Both the fixed-low experiment and the affine family admit the raw-energy estimate because it permits arbitrary first compression bits. Only the affine experiment retains the claimed conditional uniformity of the images. The samples do not prove the rank bound or the two-fold lower bound.

## What to attempt next

The most restrictive ingredient is the zeroing of B1 inputs at the 41 chosen big slots. On an ordinary early setup, the formal B1 coefficients there need not vanish. Keep their actual scalar linear constraints and seek a basis in the remaining kernel with isolated digit entries or a block minor of bounded degree. The next useful calculation is the frequency of passing that test with early masks and setup unconditioned. The separate raw-energy estimate can be applied with new fixed means, placement and multiplicities only after checking its hypotheses. A general completeness proof also needs to control paths that fail these tests.
