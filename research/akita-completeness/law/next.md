# Passing from the joint rank and score estimate to L4

[Conditional families](argument.md) · [Rational evaluation](next.py) · [Budget](next.json)

Use the good rank event, passing histogram, selection at L3, and $W\le1122345803$ from [the previous calculation](energy.md). The complement of their intersection costs at most 4,587 or 4,674 parts per million. Every additional charge below bounds a joint event within that intersection. We do not normalize by its probability.

## Response digits and images

For a fixed high tape passing the minor test, replace the B2 pair by independent uniform elements of $R$ by the [fiber count](rank.md). The entire S3 is fixed given those values and the earlier data. All 96 T3 images are then jointly uniform, including after selecting the nonce with fresh ideal challenge coins. No later event involving their digits has been disclosed.

Write $U,H$ for the weighted low and high plane energies at L3. To bound $U$, integrate over the B2 pair independently, discard the good rank indicator in this upper measure, and compare the high inputs with the independent logical digit grid. At each of 504 positions at least one fresh vector enters only once at that position. The missing positions are 224 through 231. The repeated case has 40 disjoint pairs of positions sharing one vector each. No position is in two pairs. These counts are [checked from placement](next.py). At a single position fix the challenge tuple and all other vectors. The remaining contribution is one signed weight-31 mask multiplying a packed vector. The offset is independent of that vector in this reference law.

For $X_j=(U_j-19152)/38192$, the [single-mask Fourier and overlap argument](../single/argument.md#2-two-frequencies-and-a-signed-shift) gives $X_j\le1$, $\mathbb E X_j\le(319/500)^{31}$ and $\mathbb E X_j^2\le v_1<.004862$ using the [worst gap entry](../single/bounds.json). The scalar exponential remainder for $x\le1$ therefore gives
$$
 \mathbb E e^{tX_j}\le f(t)=1+t(319/500)^{31}+v_1(e^t-1-t).
$$
Within each repeated pair use Cauchy–Schwarz at $2t$. The other positions are independent at fixed challenges and B2. In the distinct case arbitrarily pair 80 positions for the same estimate. Charge the eight missing positions their maximal excess. At $t=3/2$ the selected tail $U>10600000$ on the retained event is bounded by
$$
 \frac{\delta}{1-r}\,f(t)^{424}f(2t)^{40}
 \exp\left(-t\frac{10600000-9805824-8\cdot38192}{38192}\right)
 <8\cdot10^{-6}.
$$
Here $\delta,r$ are the grid cost and the histogram rejection bound. The first-hit factor is taken on actual passing witnesses before dropping indicators. The estimate does not condition on acceptance and then assume independent signs.

By the triangle inequality, $1024H\le(\sqrt W+\sqrt U)^2\le1024\cdot1320000$. This pointwise step allows the high plane to exceed 850,000. It does not change the protocol.

For a centered field element let $d$ sum the squares of its seven base-32 digits. On the full centered $2^{32}$ grid its mean is 514.5 and its variance is $141183/4$. The six low digits are independent and the four possible top squares conditional on them are $0,1,1,4$ in some order. With $a=2^{32}/q$, the mean and variance on the field are bounded above by $a$ times their grid values, using the grid center for the variance estimate. The absolute difference from the field mean is at most 1,026. With 96 uniform images, use total mean bound $96\cdot115248a$, variance $96\cdot416a(141183/4)$ and maximal positive centered summand 2,052 in Bernstein's inequality. The factor of two comes from the heavier packed coordinates. The tail above 11,260,000 costs at most four parts per million.

## All partials use one endpoint

Take the [evaluation-trace partials](../images/partial.md) at a fresh point $\rho\in K^9$, $K=\mathbb F_{q^4}$, with $Q=|K|$. There are 1,536 scalar coefficient functions. For each function its values on Boolean vertices are just its physical coefficient table over the 512 positions. The sufficient test is that each table is nonconstant and no two tables are affinely proportional over $\mathbb F_q$.

* The [second implementation](verify.py) verifies all 768 tables of rows 0 through 5 by subtracting the first entry, dividing by the greatest common divisor and normalizing the first nonzero sign. All are nonzero and distinct. The differences are at most 32, so no nonzero two-by-two determinant can vanish modulo $q$.
* In rows 6 through 11 the numbers of columns with high images excluding both potentially copied blocks are 80, 224, 136, 248, 192 and 40. For a relation touching such a row with nonzero coefficient, use 40 of those positions. Conditional on all other relevant digits, the relation at each position involves a nonzero linear combination of one or two distinct rows of the invertible packing. It has probability at most $1/16$ by fixing all but one nonzero logical coordinate. The 40 positions are independent under the reference law. This uses the prior B2 substitution so no suffix can adapt to the chosen digits. Union over oriented pairs, slopes and intercepts, including zero slope, costs at most $\delta\,1536^2 q^2/16^{40}<2^{-74}$.

On a passing table, any nonzero base-field linear combination of one or two scalar coefficients of the partials is the field trace of a nonconstant multilinear polynomial over $K$. This follows by writing the output linear functional on the 32-dimensional $K$-space using the trace pairing. Its nonconstancy already holds on Boolean vertices. In a variable in which this polynomial depends, the slope is a nonzero polynomial of degree at most eight in the other variables. It vanishes with probability at most $8/Q$. Otherwise averaging that variable annihilates the additive character. Fourier inversion on one or two base-field coordinates bounds the difference from the uniform law in summed absolute mass by $8q^2/Q$. In particular there is no joint-independence claim for all coefficients.

Center each $d$ at its exact field mean. Under the independent pair reference, distinct centered products have zero expectation. The squared centered total partial score has expectation at most
$$
 12\cdot416a(141183/4)+(12\cdot224\cdot1026)^2\,8q^2/Q .
$$
The upper-tail second-moment bound at 1,670,000 uses distance from $12\cdot115248a$. It costs less than 2,139 parts per million. This step requires an unconditioned fresh ideal position endpoint before any extra checks or restrictions. The direct law has that endpoint independent of the input and nonce tapes.

## Final arithmetic

Use [the earlier binary allowance](../fullrank/joint.md) and the [fixed-input L4 retry inequality](../fullrank/retries.md), including its filtered sampler and covariance hypotheses. On the retained event the energy is at most
$$
 10600000+1320000+11260000+1670000+49152=24899152.
$$
The corresponding bound on L4 exhaustion is $\exp(.000163(24899152-24980000))<2\cdot10^{-6}$. Summing the separate upper charges yields the [two-fold bounds](next.json). These numbers apply to the conditional two-fold experiment only. They do not control the mass of excluded early histories, the entire protocol, or the probability of every honest proof completing.
