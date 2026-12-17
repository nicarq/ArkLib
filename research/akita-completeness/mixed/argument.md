# The distribution calculation

## Model

Use the [pinned experiment](../exterior/argument.md#experiment), $q=2^{32}-99$, the original address reuse, the direct ordinary opening point and the unfiltered signed [mask stream](../refs/stream.rs#L10). Inputs are fixed before setup. At L2, denote the integer response by
$$
 Z_j=\sum_{b=0}^{29}s_{b,j}m_b\quad (j<1024)
$$
in $\mathbb Z[X]/(X^{128}+1)$. The physical inputs $s_{b,j}$ have coefficients of magnitude at most 16. The 30 fresh independent masks have 31 signs each. The **same masks** occur at every position. The bound $30\cdot31\cdot16<q/2$ permits this integer lift. Analogous absolute sums at L0, L1 and L3 are at most $1024\cdot51\cdot64,\ 110\cdot31\cdot4,\ 12\cdot31\cdot16$.

For a scalar $z$ put $d(z)=((z+8)\bmod16)-8$ and $m(z)=d((z-d(z))/16)$. These functions extend the first two digits to all integers, including failed draws. On a passing draw they are the low and middle planes used in [the physical packing](../law/prefix.hpp). Each plane at a position has energy $\sum_i w_i d_i^2$, where the weights repeat $1,2,2,2$ and sum to 224. The squared norm identity comes from the singleton and Hadamard pairs in that packing.

## Reading a mask from low bits

Let $R=\mathbb Z[X]/(X^n+1)$ for $n=64$ or 128, with $\pi=1+X$. This is a domain by Eisenstein after translating the indeterminate by 1. The quotient by $\pi$ is $\mathbb F_2$, so $\pi$ is prime. Moreover $2$ is associated to $\pi^n$. Indeed $-X$ is a primitive $2n$th root, so evaluating its cyclotomic polynomial at 1 gives $2=\prod_{j\ {\rm odd},1\le j<2n}(1-(-X)^j)$. Each factor is associated to $1+X$ by geometric sums in both directions, using the inverse of $j$ modulo $2n$.

Consequently, for $2\nmid x$,
$$
 2^{k+1}\mid xy\quad\Longrightarrow\quad 2^k\mid y.
$$
[primeSplit and primitiveProduct](MaskBits.lean) prove this implication for a prime and the association hypothesis. The concrete ring facts above are the instantiation.

Fix an active raw position with at least one nonzero input. At L0 and L1 an embedded mask acts separately on the coefficient subsequences with stride 32 and 16 respectively. This follows by writing the input as $\sum_h X^h s_h(X^{\rm stride})$. At L2 and L3 the stride is 1. Choose the smallest coefficient valuation $c$ across the inputs at this position. Select a subsequence and source attaining it before seeing the new masks. Fix all masks except the one multiplying this source. Every response coefficient in this subsequence is divisible by $2^c$.

Divide by $2^c$ and keep the next $k+1$ bits coefficientwise. Equal readouts would imply $2^{k+1}\mid x(m_1-m_2)$, with $x$ the divided source. Take $k=3$ at L0 and $k=2$ thereafter. The mask differences are at most 4 and 2 respectively, so divisibility by $2^k$ forces equality. [distinctBits and targetCount](MaskBits.lean) give injectivity and the target count. Three bits really can be necessary for this proof. An all-ones source times $2(1-X)$ gives the constant polynomial 4. The difference comes from swapping opposite signs at the first two sites of the first support. Two bits would coincide.

| Level | Mask dimension | Bits in mask | Largest $c$ | Readout width | Sufficient digit planes |
|---|---:|---:|---:|---:|---:|
| L0 | 64 | 128 | 6 | 4 | 4 of 6 in base 8 |
| L1 | 128 | 129 | 2 | 3 | 2 of 3 in base 16 |
| L2 | 128 | 129 | 4 | 3 | 2 of 3 in base 16 |
| L3 | 128 | 129 | 4 | 3 | 2 of 2 in base 32 |

The low planes recompose to the scalar modulo the product of their bases, even for negative digits. At L2 a target for the first digit alone also suffices when $c\le1$. The distribution on the first $2^K$ shell elements is uniform by the stream rule. For any family of $B$ projected templates, the probability of at most $t$ mismatches from one template in one chosen position in one draw is at most
$$
 2^{-K} B\sum_{i=0}^{t}\binom ni(2^{k+1}-1)^i .
$$
The templates may depend on the prefix and other masks, with the tested mask left fresh. They can describe different allowed digits at different sites. An unknown constant needs only $B=2^{k+1}$ projected templates, including when the actual constraint is equality of a **pair** of digits. If a pair agrees at many sites, its projection agrees there as well. No restriction is placed on higher digits.

[patterns.py](patterns.py) unions over every position, then uses the first-pass multiplier $1000/995$ for L0 through L2 by the [earlier overflow bounds](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). At L3 it unions over 4,096 attempts without assuming any pass bound. These are joint selection probabilities, conditional only on the prefix before that level. Results at different levels may be combined successively by conditioning when each bound is uniform over the preceding prefix. An entirely zero source is excluded because its response is identically zero.

## The middle digit

Fix the input and even the supports. In one fresh proposal each scalar is a Rademacher sum $Z=\sum a_i\varepsilon_i$ with $|a_i|\le16$. Write $c_j=\mathbb E\cos(j\pi Z/128)$. Sign symmetry permits replacing $m(z)^2$ by its symmetrization $F(z)=(m(z)^2+m(-z)^2)/2$ in expectation. The asymmetry at the digit carry matters.

[middle.py](middle.py) verifies at all 256 residues
$$
 1000 F(z)\le 24980+\sum_{j=1}^7 b_j\cos(j\pi z/128),
 \qquad b=(-28653,6376,-3054,1481,-957,508,-281).
$$
It starts from $\cos(\pi/2)=0$, halves the angle six times by outward integer square roots and propagates $\cos((r+1)x)=2\cos(x)\cos(rx)-\cos((r-1)x)$ on a $2^{-320}$ grid. All products take the endpoint appropriate to the sign. The minimum certified slack for $F$ is over 0.0038.

Independence of signs gives $c_j=\prod_i\cos(j\pi a_i/128)$. For $2\le j\le7$, the angle $x=\pi |a_i|/128$ satisfies $x\le jx\le\pi-x$. Thus $|c_j|\le c_1$ and $c_1\ge0$. Since $b_1+\sum_{j=2}^7|b_j|<0$, the expected square is at most 24.98. For a fixed prefix, the first passing draw has the proposal law conditioned on the coefficient check passing. Divide the nonnegative upper bound by the pass probability, at least 0.99528, to get 25.1. This also bounds the joint contribution when additional downstream restrictions are dropped. It need not bound the conditional expectation after imposing any such restriction. [MiddleDigit.lean](MiddleDigit.lean) verifies the trigonometric comparison and the numerical implication given the pointwise certificate.

## Which positions are covered?

First work with uniform setup and one draw at each level. Freeze the root, the ordinary point and the independent early coins. Restrict to legal L0 draws when constructing S1, since other histories do not reach L3. The first 60 rows of S1 are fixed because they contain the six response planes. A nonzero one produces an individually uniform T1 image. It has a short unit entry in $R_{2048}$ by the [two-component argument](../carry/argument.md#local-linear-observations). This statement uses a marginal of the original setup. It allows different T1 images to be identical.

T1 image $r$ contributes 128 physical S2 cells beginning at absolute slot $15808+128r$. The position in the L2 response is this slot modulo 1,024. Rows in the same residue class modulo 8 supply the same positions under distinct mask indices. Split the one class straddling a 1,024 boundary at that boundary. There are seven groups of 128 and two of 64. Each group uses whole digitizations of native field words. For a chosen T1 row inside a group, all entries under its mask in that group come from this image. This last property is why the split is needed. [coverage.py](coverage.py) checks the geometry.

Call a class covered when two or more of its S1 rows numbered 0 through 59 are nonzero. This test is made before looking at the uniform setup or the new L2 masks. Use the two lowest eligible row indices. A single class is enough for a local comparison. For a fixed root the chosen set of classes can vary with the L0 draw. Bounds for the covered part hold uniformly at fixed early coins, so there is no union over choices.

An alternative test uses the root alone. A digit column $k<2560$ is active if at least one of the 1,024 input blocks has a nonzero degree-2,048 ring entry there. Credit row $r$ if one such $k$ has $6k,\ldots,6k+5$ entirely in $[256r,256r+255]$. Choose two credited rows per class when possible. The probability of a zero response at a designated column in a single L0 proposal is at most $2^{-128}$ by [the mask argument](#reading-a-mask-from-low-bits). Charge $16\cdot2^{-128}$ before selection for any designated zero. On a passing draw, a nonzero response needs at least one nonzero digit, proving activation. Each class has at least seven rows, each with at least 42 whole columns. Failure to credit two rows requires at least $6\cdot42=252$ absent columns. Hence 2,309 active columns suffice. The test can also pass on much sparser roots.

## Comparison for a whole group of low digits

Take a covered group of $n=64$ or 128 positions. Let $z$ be all $128n$ raw coefficients modulo 16. For this argument extend $z$ through a failed L2 proposal by reduction, with all unsupported earlier computations filled by their local extensions. The selected event uses only legal histories. In bounding a nonnegative moment one may remove the L1 acceptance restriction once the fixed S1 inputs of the two T1 rows are known. Those two image cells remain defined by the same tape even off the passing event. Unspecified S2 entries there can be arbitrary functions of the earlier randomness, independent of the new masks.

Construct a comparison variable $z'$ for the proof only. At every position independently, add a random offset uniform on the following subgroup of $(\mathbb Z/16)^{128}$.

1. Add 0 or 2 with equal probability independently in each of eight lanes, using the same choice at all 16 sites $i$ with a particular $i\bmod8$.
2. At every site add an independent uniform multiple of four modulo 16.

The subgroup has these representatives because adding two lane vectors can be reduced back to one by multiples of four. A frequency $\eta$ survives averaging exactly when all coordinates are multiples of four and the parity sum of $\eta/4$ in each lane of each position is even. This smoothing preserves the original parity at every site. In particular, no uniformity of that parity is required.

For every other frequency we claim
$$
 \left|\mathbb E\chi_\eta(z)\right| \le \epsilon,
 \qquad \epsilon=1.0001\,2^{-91},
 \qquad\chi_\eta(z)=\exp(2\pi i\langle\eta,z\rangle/16).
$$

**Two separate second moments.** Freeze setup first. The character factors over the 30 independent mask draws. Bound all but the two chosen factors by one. If their absolute values are $a,b$, then $ab\le(a^2+b^2)/2$. Each squared expectation can now be averaged separately over just its T1 marginal, even if the two marginals use the very same setup entries. By injectivity of eight-digit representation, comparison with independent logical digits costs at most $(2^{32}/q)^{2048}<1.0001$ for each such expectation. Apply this comparison to the nonnegative squared absolute value before expanding it. The two costs are averaged.

**The collision count.** In the independent digit law expand the squared absolute value with two independent copies of the mask. Let $D$ denote their difference after the involution $X\mapsto X^{-1}$. This implements transposition of negacyclic multiplication and preserves the divisibility tests below. Orthogonality of the independent logical digits forces $\psi^\top(\eta_j D)=0\bmod16$ at every position, with $\psi$ the packing matrix. Since its blocks are singletons and signed Hadamard pairs this implies $\eta_jD=0\bmod8$. It suffices to use one position.

* If $\eta_j$ has an odd coefficient, the primitive product implication gives $4\mid D$. The masks agree. If $\eta_j$ is even with some coefficient equal to 2 modulo four, the same implication after dividing by two gives $2\mid D$. The two supports must agree, which costs $2^{-98}$.
* Otherwise write $\eta_j=4u$ at a position with an odd lane sum in $u$. Over the binary field, reducing modulo $(X+1)^8=X^8+1$ computes precisely those lane sums. Thus $\pi^8\nmid u$. Since $2\mid uD$, [sharpSplit and laneCollision](MaskBits.lean) give $\pi^{121}\mid D$. Modulo two the ideal $(X+1)^{121}$ has binary dimension seven in $\mathbb F_2[X]/((X+1)^{128})$. For one support held fixed there are at most $2^7$ possible other supports among the $2^{98}$ equiprobable ones. The cost is at most $2^{-91}$.

This proves the claim. The collision law above is for an auxiliary independent digit grid. No part of the proof samples two versions of the real setup. By Fourier inversion, for any fixed test polynomial $P$ in the digits,
$$
 |\mathbb E P(z)-\mathbb E P(z')|\le \epsilon\|\widehat P\|_1
$$
with normalized Fourier coefficients. This is a bound for observables with a controlled sum of absolute coefficients. It leaves statistical distance uncontrolled. [twoMasks and spectrumCost](DigitMix.lean) verify the arithmetic of the two steps given the second moments and the bounds on the modes.

## Moment calculation

Let $\mu_2(x)$ be 22 on even digits and 21 on odd ones. These are the mean squares on the respective parity classes. At position $j$ set
$$
 X_j=\sum_i w_i\big(d(z_{j,i})^2-\mu_2(z_{j,i})\big),\qquad
 L_j=\sum_i w_i d(z_{j,i})^2\le4928+X_j.
$$
Here $L_j$ is the energy of a whole packed low cell. The Fourier constant and parity mode of $d^2-\mu_2$ vanish. The other magnitudes are $1/(2\sin^2(\pi k/16))$ for $k\ne0,8$ by cyclic second differences. They sum to 42. For an elementary check, the second difference is constant except for a negative spike at $-8$, so the signs of the nonzero coefficients align when evaluated at $-8$. The value there is $64-22=42$. Thus $\|\widehat X_j\|_1\le9408$. The sum norm is submultiplicative by convolution.

Condition on the original vector in the comparison law. The shifts are independent across positions. Within a cell let $\mu_4=(24,21,20,21)$ be the four conditional mean squares modulo four. Write the centered comparison variable as $A+Y$, where $A$ sums the weighted differences $\mu_4-\mu_2$ after the lane shifts and $Y$ sums the residuals after the independent lifts. In each lane the contribution to $A$ is a fair sign times a fixed scalar of magnitude at most 32 or 64. Two lanes have the first bound and six the second. This gives upper bounds $a_j$ on the even moments of $A$ by using the maximal sizes. For odd absolute moments use $\lceil\sqrt{a_{j-1}a_{j+1}}\rceil$. This use of Cauchy–Schwarz is necessary because $Y$ can depend on the lane shifts.

Conditional on those shifts the site residuals are independent. For each required order the absolute value of each signed moment is bounded by the moment of a uniform draw from $(-24,-8,-8,40)$. [moments.py](moments.py) checks all four lists for every order used. Combine those moments with 32 weights of 1 and 96 weights of 2, giving $y_j$. Use
$$
 M_k=\sum_{j=0}^k\binom kj a^{\rm abs}_{k-j}y_j
$$
as the cell moment bound. For even indices use the even bounds themselves. The signed first moment is exactly zero, so set $M_1=0$. This gives $M_2=266240$. All higher bounds are uniform in the original vector. Multiply the moment sequences by binomial convolution for independent comparison cells conditional on that vector.

The same recurrence applies to $a X_j+bX_j^2$ for fixed nonnegative $a,b$, using moment bounds $\sum_{i=0}^k\binom ki a^{k-i}b^i M_{k+i}$. For a group sum with Fourier sum norm at most $B$, add $\epsilon B^k$ to its even moment bound. Take upper integer $k$th roots and sum across groups by Minkowski. This allows arbitrary dependence across groups. All operations, including the probability comparisons, use exact integers or rationals.

For full coverage, exceeding weighted mean $t>22$ implies $\sum X_j>1024\cdot224(t-22)$. Markov at the best even order checked in [bounds.tsv](bounds.tsv) gives the result, charging the possible zero L0 responses for the root-only test. With partial coverage one can instead sum just the bounds of the covered groups and divide by the corresponding number of cells. The table of mean thresholds concerns full coverage.

## Return to rejection

Use the [rotation score](../exterior/argument.md#a-sharper-score-for-a-fixed-l3-witness) $R=\sum_{i<512} C(E_i)/S$, $S=512\cdot10^9$. Remove just the covered low cells, in slots $3j$ for covered $j<1024$. This leaves $n_i=0,1,2$ removed cells per column $i$. Let $c_i$ include every remaining energy, charging each binary cell in slots 5712 through 5903 at its maximum of 224. **All 300 T2 matrix images remain.** No conditioning on $c_i$ occurs in the probability estimate.

For $i<80$ take $(a,b)=(242000,130)$, elsewhere $(105000,60)$. Use the [increasing convex penalty](../exterior/Residual.lean)
$$
 H(x)=b\left(\max(0,x+a/(2b))^2-(a/(2b))^2\right).
$$
The new residual is $G=S^{-1}\sum_i G_i(c_i)$, where $G_i(c)=C(c)$ if $n_i=0$, and for $n=n_i>0$,
$$
 G_i(c)=\max_{0\le y\le9200n,\ y\in\mathbb Z}
 \left\{C(c+y)-\lfloor nH(y/n-4928)\rfloor\right\}.
$$
Monotonicity permits enumerating only the first point of each price interval. [verify.py](verify.py) checks this against exhaustive integer enumeration at selected boundaries for all three cell counts.

Except when some removed cell exceeds 9,200, use the actual sum of removed energies as $y$. Convexity, $L_j-4928\le X_j$ and the upper bound $H(X_j)\le aX_j+bX_j^2$ give
$$
 S(R-G)\le\sum_{j\ {\rm covered}}(a_{i(j)} X_j+b_{i(j)}X_j^2),
 \qquad i(j)=3j\bmod512.
$$
[clippedPenalty and pricePair](DigitMix.lean) check the scalar and two-cell steps. This calculation holds pointwise, allowing the other planes to depend on the removed plane in any manner.

The exceptional probability for one covered cell is bounded by the minimum of $(M_k+\epsilon\,9408^k)/(9200-4928)^k$ over the even orders 2 to 64. This is below $2^{-41}$. The sum of upper tenth norms of the polynomial charges is 30,584,910,745 for all nine groups. Using a subset only decreases the upper bound. Freeze the eligible set before applying the group estimates, so that every coefficient in the test polynomial is fixed. Markov at $0.315 S$ bounds the excess probability. The sum $u$ of that term, 1,024 cell tails and the conservative $16\cdot2^{-128}$ allowance is below $2^{-23}$ for one uniform draw at each early level. The last allowance is optional for adaptive coverage.

Apply the [setup and first-passing transfer](../exterior/argument.md#how-often-does-the-score-exceed-the-residual) to get $1.009(64u^9)^{1/10}$ in the ideal model. This uses independent ideal setup words with address reuse, per-word total variation at most $q/2^{64}$ from uniform and at most $2^{23}$ addresses. The factor 1.009 bounds first selection at L0 through L2. The estimates are joint with reaching L3. They do not condition on successful selection of an entire history.

On $G\le0.670$ outside the exception, $R\le0.985$. The chance of exhausting 4,096 fresh L3 attempts given that history is at most $0.985^{4096}$. The [strict comparison](moments.py) verifies
$$
 1.009(64u^9)^{1/10}+0.985^{4096}<2^{-20}.
$$
Thus for every fixed honest root and ordinary point, $\Pr[J\land\text{L3 coefficient exhaustion}]\le\Pr[J\land G>0.670]+2^{-20}$. In the [eleven examples](results.tsv) the five that use full coverage pass with scores at most 0.666872. The six narrow examples pass without dropping any low cells. This does not establish the distribution of $G$.

## Research and verification scope

The [Graphify record](graph.json) pins seven searches, a catalog query, the snapshot, source hashes, claim identifiers and PDF pages. Two distinctions influenced the calculation.

* [Tailorable Codes, PDF p. 14](https://eprint.iacr.org/2024/1243.pdf#page=14) decomposes a **joint** negacyclic product distribution using spaced coefficient groups under its own sampling hypotheses. That suggested working with a whole group and tracking what is independent inside the comparison. Here we keep the true masks and introduce the spacing only in the proof. The [paired coefficient calculation, PDF p. 13](https://eprint.iacr.org/2026/2250.pdf#page=13) also uses symmetric independent coefficient distributions, which differ from the present sparse-mask law.
* [Weight of Polynomial Products, PDF p. 2](https://eprint.iacr.org/2025/2180.pdf#page=2) distinguishes uniform fixed-weight inputs from a binomial model and flags the extra assumptions behind product-weight estimates. Here the collision count uses the actual truncated set of $2^{98}$ supports.

[readout.hpp](readout.hpp) recomputes the integer L2 response directly from the stored inputs and masks, checks the three-bit projection, reproduces the physical digit planes, and records which early rows are active. [replay.sh](replay.sh) instruments the [corrected history generator](../reference/profiles.cpp) in a temporary directory and checks its outputs against all eleven previous hashes. No setup, verifier or prover code in the two implementations is changed.

The proof combines the stated mathematical derivations with exact calculations. The Lean checks cover divisibility and counting given their ring hypotheses, the two-mask comparison, the Fourier norm and penalty inequalities, a moment tail step, and the cosine estimates given the pointwise bound. The instantiation in cyclotomic rings, the sampler and setup arguments, the moment recurrence, the finite tables and the link to the actual schedule remain outside an end-to-end Lean theorem.
