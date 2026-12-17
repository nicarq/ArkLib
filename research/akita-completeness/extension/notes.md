# L4 admission with dependent rows and dense inputs

Private research draft, 15 December 2026. The calculation concerns the [30-variable fp32 dense schedule](../witness/input/fp32_dense.aks), with the root numbered L0. It keeps all parameters, the redundant encoding, retries and the 73,231-byte proof format unchanged. Read [the L4 obstruction](../independent/README.md) first.

## Result and limits

Let $S_3$ be the physical L3 input after packing. There are 5,904 live polynomials in 12 rows of width 512, with 240 final padding slots. Write $T$ for the packed digit energy of the L3 inner matrix images, $Z$ for the packed response digit energy, $P$ for the partial opening digit energy, and $C$ for the final binary and alignment energy. All four refer to **input to L4**. Put $R_0=Z+P+C$. Under the model below, for each of the following classes $\mathcal C$,

$$
\Pr[\mathrm{Reach}_4\land\mathcal C\land\text{all 4096 L4 attempts fail}] < 2^{-170}.
$$

| Class | Restrictions | How much is covered |
|---|---|---|
| Sparse | At most 26 nonzero ring entries | Every rank, arbitrary legal digits and arbitrary dependence on setup. The earlier result needed a right inverse and at most 24 entries. |
| Signed monomials | Fix the support and one compatible monomial per occupied position before setup. Allow arbitrary signs. | Up to all 5,904 live slots, including repeated rows. This density is at polynomial level. |
| Fixed row families | At most $2^{548}$ possible rows at each row index, fixed before setup, and $R_0\le8,720,000$ | Includes a [replayed history](occupied.json) with 344 polynomials dense in every coefficient, six other polynomials and two identical nonzero rows. |
| Arbitrary rows, treated separately | Sufficient linear observations as below and $R_0+3072\sum_i h_i\le10,760,000$ | No support or row-family size restriction. Zero rows contribute zero. Equal rows are allowed. |
| Arbitrary rows, treated jointly | Same observation model and $R_0+3072 h_{\rm all}\le12,420,000$ | Larger residual allowance when many images remain jointly uniform. Strong dependencies can make this test vacuous. |

The event can also be the union of up to six such fixed choices of certificate. One may not pick arbitrary new dictionaries after seeing the setup. The result concerns joint probability, with no division by the chance of reaching a class. The mass of histories outside these classes is still unknown. Other folds and the terminal payload remain separate obligations.

## Model

Use the direct single-group transitions of [the prefix calculation](../reachability/prefix.md), no setup offloading, independent fresh fold tapes and ideal setup addresses as in [Akita, Section 4.3](../refs/akita.pdf#page=32). The setup consists of at most $2^{23}$ independent field words, each within total variation $q/2^{64}$ of uniform, $q=2^{32}-99$. Repeated addresses read the same word. For the affine argument only, require the earlier observations and independent tapes described below. All successful L4 challenge tuples use independent uniform draws from the filtered weight-31 shell and the [one-sided covariance bound](../proof.md). The result is conditional on that computer-assisted argument and on the model. It is not an end-to-end Lean theorem or a statement about the deterministic setup seed of the deployed prover.

## Why a row suffices

The setup matrix $A$ at L3 is $8\times512$ over $\mathbb F_q[X]/(X^{128}+1)$. The prime $q$ has order 64 modulo 256. Every root of $X^{128}+1$ is a primitive 256th root, so its Frobenius orbit has length 64. With $i=983270775$ we have $i^2=-1$ modulo $q$, and the two factors $X^{64}\pm i$ are irreducible of degree 64.

Each physical input polynomial has coefficients in $[-16,16]$ because L2 uses balanced base 16 and the packing adds or subtracts at most two digits. Write one as $a+X^{64}b$ with both degrees below 64. Vanishing in either field would force $a_j^2+b_j^2=0\bmod q$ for all 64 pairs. Each sum is between 0 and 512, so every coefficient vanishes. Thus every nonzero short polynomial is a unit. [The exact check](bounds.py) verifies primality, the order, both roots and all 1,089 possible pairs.

For a fixed nonzero row $s$, a single unit position gives a bijection from the corresponding free matrix entry to each output polynomial, holding the others fixed. Under uniform setup this makes $As$ uniform on 1,024 scalars. Zero rows have zero image. Two identical rows have identical images. The proof only uses single-row marginals until explicitly stacking the maps in the joint test.

## A digit-energy tail

For a uniform field element, the six low balanced base-32 digits encode one residue modulo $32^6$. Each such residue occurs at most four times under centering. The top digit has magnitude at most two. In the trace packing the weights in each group of four scalar coordinates are $1,2,2,2$ because the mixed terms in $(a+b)^2+(b-a)^2$ cancel. Plane order preserves these weights.

For $t>1$ set $B_j=\sum_{x=-16}^{15}t^{jx^2}/32$ and $H=(2^{32}/q)^4 B_1^6 B_2^{18}$. For $g$ independent uniform rows of images, the probability of $T>u$ is at most
$$
H^{256g}t^{-(u-7168g)}.
$$
The constant 7,168 is the maximum top-plane energy per row. [bounds.py](bounds.py) rounds the threshold per group down and the exponential factor up to a dyadic rational before exponentiating. [results.json](results.json) gives the checked exponents.

| $g$ | $t$ | $u$ | Probability below |
|---:|---:|---:|---:|
| 1 | 1.0037 | 1,203,000 | $2^{-213}$ |
| 1 | 1.0028 | 1,290,000 | $2^{-754}$ |
| 1 | 1.0015 | 1,120,000 | $2^{-219}$ |
| 12 | 1.0005 | 11,780,000 | $2^{-218}$ |

### Sparse and fixed row families

For $k$ nonzero polynomials in a row, at most $(512\cdot16^{128})^k=2^{521k}$ ordered descriptions suffice. The alphabet is $-8$ through 7. At threshold $1203000+98200k$ the first tail gains more than $523k$ bits. Union over nonzero $k$ costs a factor bounded by $\sum_{k\ge1}4^{-k}=1/3$ after cancellation. The resulting failure probability for one row index is below $2^{-206}$. This is a simultaneous bound in setup space and survives arbitrary earlier selection. Across 26 nonzero positions $T\le16,989,200$. Each possible nonzero response position costs at most $2\cdot128\cdot256\cdot7/4=114688$, counting both digit planes. At all prefixes $P\le12\cdot128(6\cdot256+4)7/4=4139520$ and $C\le49152$. Thus total energy is at most 24,159,760. With 27 entries this certificate gives 24,372,648, above the chosen cutoff.

For a fixed dictionary of at most $2^{548}$ choices per index, the second tail gives less than $2^{-206}$ per index and total $T\le15,480,000$. A signed monomial in each occupied position takes only one sign bit once the support and shifts are fixed. Each coefficient in the L3 response is then at most 12 in magnitude, so its high digit vanishes. By Cauchy–Schwarz and the challenge squared norm of 31, $Z\le2\cdot12\cdot31\cdot5904=4392576$. The factor two accounts for packing. Total energy is at most 24,061,248. Signs may depend arbitrarily on the setup.

### Dense adaptive inputs

For a fixed independent tape, suppose an adaptive decision tree determines $S_3$ using affine observations of the same uniform setup vector $x$. Each next linear part and offset are fixed by earlier answers. One can reveal products at already fixed inputs and perform arbitrary deterministic operations on their values. Include every setup dependency needed to fix the input. An arbitrary setup-dependent root cannot be treated as fixed for free. Revealing the whole setup is always possible, but then the test can lose all power. One can stop as soon as $S_3$ is determined, before imposing any further success events. The independent tapes must give a valid deferred-decision representation of earlier coins.

At a leaf the constraints are $Mx=b$. The conditional setup is uniform on this affine space, since all branching used those answers. For a fixed image map $L:x\mapsto As$ the number of independent output scalars is
$$
r=\operatorname{rank}\binom{M}{L}-\operatorname{rank}M .
$$
This is the rank of $L$ on $\ker M$. Choose $r$ independent output coordinate functionals on the kernel. Their joint law is uniform by equal fiber sizes. The missing $h=1024-r$ outputs may depend arbitrarily on them. For a stack of 12 maps use $h_{\rm all}=12288-r$. In the separate-row test skip zero rows, setting their charge to zero.

Replace the missing coordinates in the analysis by fresh uniform scalars. The six low digits in any one removed scalar contribute at most $6\cdot2\cdot16^2=3072$. The top planes of all coordinates were already charged in full. Therefore the old low energy is at most the new low energy plus $3072h$. The last two rows of the tail table apply with this additive shift. No randomness or opening is added to the protocol. No joint independence between repeated rows is assumed in the separate calculation.

All choices of pivots depend only on the leaf. A union bound over at most 12 row tests gives less than $2^{-201}$ under uniform setup. Averaging over leaves and the earlier tapes preserves that bound without counting all transcripts. The event controlling $R_0$ may be checked later since the probability being bounded is an intersection. The bound does **not** claim that $T$ remains uniform after conditioning on later admission or a favorable $R_0$.

## A reached example for both tests

[occupied.py](occupied.py) keeps the original fixed root and early challenge signs. It keeps the three setup impulses needed before L2 and uses a single new ideal setup table for the entire history. At the six L2 impulses, 43 selected matrix entries produce scalar values 0x11111111 or zero. For each polynomial the first half of the logical digits repeats $(1,0,0,0)$ and the second half consists of ones. All eight digit planes therefore pack to the all-ones polynomial. The replay verifies the shared reads and that all B images through L2 vanish. The same zero-point and evaluation assumptions as in the [prefix construction](../reachability/prefix.md) apply.

There are 344 completely filled polynomials and six other active ones. Rows 6 and 7, numbered from zero, coincide and are nonzero. All 12 rows are nonzero. On the last six rows the L3 signs alternate on indices 0 through 30. Their negacyclic product with the all-ones polynomial has all entries in $\{-1,1\}$ by the alternating partial sums. The six earlier occupied positions cost at most $6\cdot114688$ even if another term overlaps. Elsewhere $Z$ costs at most $2\cdot6\cdot344\cdot128$ by Cauchy–Schwarz. Together this gives 1,216,512. The replay measures 289,158. A fixed family containing this example permits a single arbitrary short packed entry in each of the first six rows and any zero or all-ones pattern in each of the others. The dictionary bound applies with the stated residual condition.

For a second check, the Rust harness records all 128-coefficient setup chunks used in earlier A and B products on nonzero columns. This fixes their values including the formal products for the quotient check. Other setup maps applied to zero inputs require no reads. There are 929 distinct chunks. For each row and each of the eight output polynomials, one untouched nonzero source position suffices as a unit pivot. Distinct output polynomials have disjoint A rows. Six of the 96 row-output pairs have no such pivot and are charged in full. This gives $\sum h_i=768$ for this coordinate exposure. The total upper bound is $13440000+3072\cdot768+1216512+4139520+49152=21204480$. [The trace](occupied.json) includes all pivot counts. It is a support construction in the ideal model. No frequency is inferred from it.

The [synthetic checks](test_extension.py) also include all 5,904 slots occupied, and a separate relaxation with all 755,712 physical coefficients nonzero and pair cancellation. No honest-history reachability is claimed for those two extremes.

## Transfer to the ideal setup law

For each scalar write its likelihood ratio relative to uniform as $1+X$. Total variation at most $\epsilon=q/2^{64}$ implies $|X|\le q\epsilon<1$, $\mathbb EX=0$, and $\mathbb EX^2\le2q\epsilon^2<2^{-31}$. The last bound uses the squared positive and negative masses separately. The eighth moment is at most $1+247\cdot2^{-31}$ by binomial expansion. For at most $2^{23}$ independent scalars the joint eighth moment is less than $e<4$. Earlier independent coins leave the likelihood ratio unchanged. Hölder gives
$$
\Pr_{\rm ideal}(\mathrm{bad})\le 4^{1/8}(2^{-201})^{7/8}<2^{-175}.
$$
This transfers the exceptional event as a whole. It requires no comparison of rare conditional distributions after many setup reads.

## Admission and retries

Off the exception in each class, $E=T+R_0\le24200000$. Conditional on constructing the fresh challenge tuple, the one-sided covariance calculation and Markov bound L4 energy failure by $31.02821 E/776026197$. Encoding must also succeed. For each position $\ell$ let $e_\ell$ be the sum of squared physical entries across its eight blocks. The sum over positions is $E$, and $e_\ell\le L=7\cdot57344+256$ since the eighth block has only binary digits or padding. Every coefficient has magnitude at most 32, and $8\cdot31\cdot32<q/2$ prevents wrap.

For a scalar row in one block, averaging over signs gives products of $\cosh(v_j\log r)$ on a uniform size-31 subset. The elementary symmetric mean is at most the arithmetic mean to power 31. This follows by pairwise averaging nonnegative inputs at fixed sum, which increases their elementary symmetric polynomial by a nonnegative multiple of the squared difference. The power series for $\cosh$ bounds each term by $1+(v_j/32)^2(\cosh(32\log r)-1)$. Use AM–GM across the eight independent blocks. Set $r=1.0213$, $a=(\cosh(32\log r)-1)/(32^2\cdot8\cdot128)$ and $f(e)=(1+ae)^{248}$. The unfiltered moment is at most $f(e_\ell)$. Convexity gives $\sum_\ell f(e_\ell)\le256+(E/L)(f(L)-1)$. Conditioning on the filters and union over the 128 rotations and both asymmetric tails gives
$$
q_{\rm enc}\le128(r^{-2016}+r^{-2081})(25/12)^8[256+(E/L)(f(L)-1)]<0.002577.
$$

The [sampler calculation](../refs/stream.rs#L494) yields 172 candidates for eight draws. A 130-bit candidate succeeds with probability at least $(12/25)\binom{128}{31}2^{31}/2^{130}$. The exact binomial probability of fewer than eight successes is below $2^{-80}$. The certificate conservatively uses $2^{-79}$. After both failure terms, the probability of passing one nonce exceeds 0.029. The [existing 12-bit retry count](../independent/sources/akita-params/src/transcript_grinding.rs#L19) therefore gives, even for six preselected certificates,
$$
6\cdot2^{-175} + (971/1000)^{4096}<2^{-170}.
$$
The exceptional mass is charged once as in [Akita, page 74](https://eprint.iacr.org/2026/1983#page=74). The proof still needs a bound on the uncovered residual energy and lost dimensions for general reached histories. In particular, neither a point probability for one residue vector nor a mean over earlier accepted nonces solves that tail problem.

## Verification boundary

[Projection.lean](Projection.lean) covers the short-pair arithmetic, the omitted-coordinate cost, summing row bounds, and averaging over leaves. [Exhaustion.lean](../reachability/Exhaustion.lean) covers the earlier finite tail and retry implications. The ring factorization, rank argument, concentration estimates, protocol interpretation and concrete calculations above remain mathematical and software arguments. [Run the checks](replay.sh) and see the [output](replay.log).
