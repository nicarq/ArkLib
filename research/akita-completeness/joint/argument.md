# A joint L3 and L4 estimate with repeated source rows

Private mathematical draft, 15 December 2026. This concerns [Akita, Theorem 10.9](https://eprint.iacr.org/2026/1983#page=73) for the pinned [30-variable fp32 dense schedule](../witness/input/fp32_dense.aks). Its [73,231-byte proof](../refs.md), oracle queries, transcript, admissibility predicates and nonce budgets are unchanged. The analysis charges exceptional **joint probabilities** over setup and honest draws for a fixed root. It makes no lower bound on the conditional probability at every reached history.

## Scope

Use the [one-draw experiment through L2](../carry/argument.md) with one shared tape, root and ordinary opening point independent of setup, and fresh independent ideal-oracle coins for distinct labels. Start at uniform setup with $q=2^{32}-99$ and change measure at the end. The [fixed-input result](admission.md) applies at L3 without any rank or stochastic assumption on the source. The transition beyond it has three additional requirements, specified below.

1. A joint distribution bound for three inputs per position, allowing other rows to copy or combine them.
2. A partition of the T3 images into at most two or three internally uniform groups, allowing arbitrary dependence across groups.
3. A budget for partial openings and the high response digits. A sufficient test on the source is given below.

For any fixed class certified before applying these estimates, probabilities include membership in the class. There is **no division by the probability of the class**. The tests are mathematical conditions used to partition a proof. None are new prover or verifier checks.

| Conditions | Event whose joint probability is bounded in the independent ideal setup model | Upper bound |
|---|---|---:|
| [L3 histogram](admission.md) only | Reaching L3 and exhausting L3 | $2^{-237}$ |
| 1–3, with or without the histogram | Selecting L3, reaching L4 and exhausting L4 | $2^{-172}$ |
| Histogram plus 1–3 along successful L3 paths | L3 exhaustion on the histogram class or L4 exhaustion on the further certified paths | $2^{-170}$ |

The last line leaves the mass of uncovered paths uncharged. An independent [local result](rows.md) proves a genuine joint law for 70 T2 images on an honest root family, under a smaller disclosure. It does **not** deliver requirement 1.

## 1. What the three inputs mean

Let $S_{3,i}[j]$ be the 128 physical coefficients in row $0\le i<12$ at position $0\le j<512$. Let $\psi$ be the [packing map](../independent/sources/akita-types/src/field_reduction.rs#L362) acting on 128 logical digits. For the response modulo 32 only, use the ring $(\mathbb Z/32)[X]/(X^{128}+1)$.

The required comparison before the L3 challenge is as follows. On the earlier paths being charged, the S3 subdistribution at uniform setup in the one-draw experiment is bounded by the pushforward of
$$
  (2^{32}/q)^{32768}\,\nu(dw)\prod_{j=0}^{511}\prod_{a=1}^{3}\mathrm{Unif}([-8,7]^{128})(dx_{ja})
$$
for some probability law $\nu$ of side information $w$. It suffices to dominate the nonnegative functions of the residue data used in the argument. An independent rank exception can be charged separately. This is a domination of measures, so the total factor is paid once. Labels, offsets, anchor indices and linear maps below must be determined by $w$ independently of the reference digits. Do not assume independence by conditioning on passing rank or nonce tests.

At position $j$, there are three distinct anchor rows containing $\psi x_{ja}$ plus fixed offsets, one per row. The other rows are offsets plus sums of fixed negacyclic multiples of these three vectors at the same position. Choices may differ by position. Thus with the twelve fresh signed challenges $C_i$ the response satisfies
$$
  z_j=a_j+\sum_{a=1}^3 G_{ja}\psi x_{ja}\pmod{32},
 \qquad G_{ja}=C_{i_a}+B_{ja}.
$$
Here $a_j$ can depend on all challenges. At this position the shifts $B_{ja}$ use only the nine non-anchor challenges. Require that **at least one** of the three effective masks have odd weight modulo two. Since every $C_i$ has odd weight, this is determined by the fixed copying coefficients evaluated at 1 modulo two. For example, a source used in just its own row or in three identical rows suffices. The other two can each occur twice, even with opposite signs. More generally the argument also applies on the subset where the displayed parity condition holds, leaving the complement uncovered. No source must be confined to a single row.

For an example of the distribution requirement, 192 jointly fresh T2 polynomials give the 24,576 raw scalars needed for three complete L3 rows. Their eight base-16 digits per scalar compare by injectivity at cost $(2^{32}/q)^{24576}$, within the stated allowance. Rows 7 through 9 use T2 indices $[34,226)$ in the [checked ordering](../compression/argument.md). The other data must be fixed or reproduced by the allowed maps independently of the free digits. A rank test only before generating the compression suffix is insufficient. The earlier [translation proof](../compression/Decouple.lean) offers a sufficient construction for particular exposure trees. The four-fresh-row case of the earlier argument is included by putting the fourth row into $w$.

## The moment comparison

Write $U$ for packed energy of the balanced low response digits. At each position the energy weights $w_i$ are $1,2,2,2$ repeated 32 times. Use the [Fourier formula](../selection/transition.md)
$$
f(y)=\operatorname{bal}_{32}(y)^2-85.5,\quad
X=\sum_i w_i f(z_i),\quad |X|\le M=38192,\quad U=9805824+\sum_j X_j.
$$
For the $k$th moment, $1\le k\le4$, expand in characters. Its difference from the moment under **independent uniform output residues** has absolute value at most $M^k$ times the following average. Draw $k$ independent sites with probabilities $w_i/224\le p=1/112$ and independent frequencies from
$$
 \alpha(r)=\frac{1}{341\sin^2(\pi r/32)},\qquad 1\le r\le31.
$$
Add frequencies at repeated sites to get a vector $t$ modulo 32. Average the absolute input character expectation for $t\ne0$, using zero contribution for $t=0$. This follows because the sum of absolute Fourier coefficients of $f$ is 170.5 and the constant term is exactly the independent-residue moment. Offset phases drop out.

Write $D=t\bmod2$. The characteristic function of each free digit vanishes at nonzero even frequencies and has magnitude at most $\rho=319/500$ at odd ones. The transpose of $\psi$ consists up to permutations and signs of 32 singletons and 48 Hadamard pairs. At a pair of odd entries before packing, their sum and difference are even and cannot both be zero modulo 32. This kills the character. One odd and one even give two odd factors. A singleton odd gives one. The latter prevents doubling the general exponent.

### The all-even term

For $D=0$, survival forces $\psi^\top G^\top t=0$ modulo 32 for an odd effective mask $G$. Such $G$ is invertible modulo 32 because it is invertible modulo two in the local ring with modulus $(X+1)^{128}$, and the inverse lifts. The packing transpose has kernel killed by 2, hence $t=16E$. The parity weight of $E$ must be even since $G^\top$ preserves parity and the binary packing kernel consists of equal pairs and zero singletons. Exclude the zero vector. This handles exact parity dependencies without approximating the whole response by uniform residues.

Put $A=1/341$. One frequency equals 16 with probability $A$. Two sum to 16 with probability at most $4A$ because at least one has circular magnitude at least 8, with mass at most $2A$ at any specified value. Three sum to 16 with probability at most $12A$ by using magnitude at least 6 and mass at most $4A$. Condition on all other draws when specifying that value. Thus the all-even contributions for $k=1,2,3,4$ are at most
$$
 0,\quad A^2,\quad 3p(4A)A,\quad
 A^4+6pA^2+3p^2(4A)^2+4p^2(12A)A .
$$
In the fourth moment these are the site multiplicities $1111,211,22,31$. In the $211$ case the repeated pair must cancel. A single occupied site cannot survive.

### Odd entries and the support count

For $D\ne0$ the product of absolute character factors is bounded by $\rho^W$ with
$$
 W=\sum_{a=1}^3\operatorname{wt}(G_{ja}^{\top} D\bmod2).
$$
The transpose just reverses the convolution mask over the binary cyclic ring. For one position fix $w$ and its non-anchor challenges. The three remaining independent anchor masks each have point masses at most $2^{-98}$ and weight 31 by the [actual truncated sampler](../refs/stream.rs#L10). Their arbitrary fixed translations do not change the maximum point mass. We use this conditioning to count a bad set at **one** position. We never assume independent challenges across positions.

Let $m$ be the valuation of $D$ at $X+1$. A product with odd effective mask has valuation $m$, and one with even mask has larger valuation or vanishes. For **fixed** $D$ and fixed product, at most
$$
 F_m=\min(2^m,\ 244263468539790\cdot2^{\max(m-64,0)})
$$
underlying weight-31 anchor masks are possible. The kernel of multiplying by $D$ is the ideal $(X+1)^{128-m}$ of dimension $m$. Modulo $X^{64}+1$ its image has dimension $\max(m-64,0)$. A folded vector of weight $s$ permits $2^s\binom{64-s}{(31-s)/2}$ weight-31 lifts for odd $s\le31$, by choosing which endpoint of each odd pair and then filling doubletons. The largest lift count gives the stated constant. Translation changes the coset only.

Let $E_{n,m}(h)$ count binary length-$n$ vectors of weight $h$ and exact valuation $m$, with $n$ a power of two. If $m\ge n/2$, both halves are equal and have valuation $m-n/2$ with half the weight. Otherwise write the halves $(a,a+b)$ with $b$ of valuation $m$ and weight $s$. For each such $b$ there are $2^s\binom{n/2-s}{i}$ choices with weight $s+2i$. This proves the [enumerator recurrence](support.py). Write $E_m=E_{128,m}$.

For a given $m$, convolve one copy per odd mask of $E_m$ and one per even mask of $\mathbf1_{h=0}+\sum_{\ell>m}E_\ell$. For a cutoff $r$ use the cumulative count through $r$, multiplied by
$$
 F_m^3\,2^{-294}
 \left\lceil\frac{\sum_{h=1}^4 E_m(h)}{32}\right\rceil .
$$
Indeed $D$ may be taken up to rotation. Rotating $D$ rotates all products without changing their weights, and every nonzero mask of weight at most four has orbit size at least 32. Only 29 valuations occur among the 11,017,632 eligible masks.

At band $b=4,8,\ldots,248$, take $v_m$ to be the first cutoff whose bound exceeds $2^{-(b+6)}$, or 65 if none through 64. Except on mass at most $29\cdot2^{-(b+6)}$ at this position, every such $D$ has $W\ge v_m$. The good events expand with $b$. Union across positions costs at most $512\cdot2^{-b}$. This is the step that replaces the earlier hard minimum-distance hypothesis.

Condition on the number of odd frequencies among the $k$ independent draws. For one or three, $D$ has odd weight, so use $\rho^{v_0}$. A singleton gets the stronger of this and $\rho^{31r+3-e-r}$ if $r$ masks are known unshifted and $e$ masks even. For two and four use
$$
 S_2=\sum_{m>0}2p^2 E_m(2)\rho^{v_m},\qquad
 S_4=\sum_{m>0}24p^4 E_m(4)\rho^{v_m}.
$$
Two odd draws contribute at most $S_2$. Four contribute at most $S_4+6pS_2$ by removing any coincident pair. These bounds count only $D\ne0$. Take the maximum over possible odd counts, add the all-even term and maximize separately at each order over $e=0,1,2$. The main calculation takes $r=0$.

## 2. The next images, dependence and selection

Write $T$ for the packed energy of 96 T3 images. At fixed earlier observations determining S3 and the candidate response, require a partition of the 96 images into $c=2$ or $3$ groups so that within each group all nonzero-designated outputs are jointly uniform field polynomials. Deterministically zero outputs are allowed. The partition and which outputs are fixed zero must be known from the earlier observations. For example repeated pairs fit two groups if one representative from each pair is jointly uniform. Incremental surjectivity of each group separately on the remaining affine setup fiber suffices. There is no assertion of independence **between** groups.

Use Hölder on the groups with exponent $c$ and the [six low planes and deterministic top-plane charge](../selection/transition.md). For any $\theta>0$ this gives
$$
 \mathbb E e^{\theta T}\le e^{86016\theta}
 \left[(2^{32}/q)^4 B_1(c\theta)^6B_2(c\theta)^{18}\right]^{3072/c},
\qquad B_w(t)=\tfrac1{32}\sum_{v=-16}^{15}e^{twv^2}.
$$
The inequality is applied on the eligible leaves. First integrate T3, then drop the corresponding good-test indicator from the remaining nonnegative expectation. Only then apply the digit domination for $U$. The upper bound holds uniformly in the remaining data. Conditioning on a favorable rank event after the fact could give a different answer.

For each band use the [first four reference moments and Taylor remainder](../selection/transition.md), with $m_k$ the reference moment plus the new error times $M^k$, $m_0=1$. Bound the one-position centered exponential moment by
$$
 G_b(\theta)=\sum_{k=0}^3 m_k\theta^k/k!+
 (m_4/M^4)\left(e^{\theta M}-\sum_{k=0}^3(\theta M)^k/k!\right).
$$
This uses $|X|^k\le X^4 M^{k-4}$ for $k\ge4$. Conditional on all challenges and $w$, the free digits across positions are independent in the comparison law. Thus for $U+T>u$ use the product of the preceding T3 factor, $(2^{32}/q)^{32768}$, $G_b(\theta)^{512}$ and $e^{(9805824-u)\theta}$. For $U$ alone omit the T3 factor. Cap each conditional probability bound at one, retaining the digit comparison factor if necessary. Equivalently cap the **entire joint band contribution** by its band mass bound, since the latter holds for any actual earlier data before taking the reference law.

Partition by the first successful band. Conditional on earlier labels, band $b$ has mass at most $\min(1,512\cdot2^{-(b-4)})$. Charge the final failure set $512\cdot2^{-248}$ in full. A separate $\theta$ may be used in each band. Multiply by 1.009 for early selection and by 26 for the [histogram class](admission.md). The [directed calculations](tails.py) yield the following [joint upper bounds](tails.json) at uniform setup, including both multipliers.

| Event | T3 groups | Upper bound |
|---|---:|---:|
| $U>11000000$ | No requirement | $2^{-205}$ |
| $U+T>22200000$ | 1 | $2^{-207}$ |
| $U+T>22200000$ | 2 | $2^{-203}$ |
| $U+T>22250000$ | 3 | $2^{-203}$ |

If only two independent unshifted inputs are available this method gives just 132 uniform bits at 22,200,000 with two T3 groups. This is an inconclusive upper bound. It gives no evidence of a failure at that rate.

## 3. High digits, partials and L4

Write $W_z$ for the raw signed response energy using the same weights as $U$. For fixed source and fixed challenge supports form the 372 columns of the response linear in the signs, with each scalar multiplied by the square root of its weight. Let $G$ be the Gram matrix, $D_0$ its trace, $B$ its off-diagonal part, $F\ge\|B\|_F$ and $L\ge\max(0,\lambda_{\max}(B))$. A sufficient test is
$$
 D_0+25F+300L\le1100000000.
$$
It suffices that the test hold on supports included in the class. To use it on every support for a fixed source, verify it for all allowed support tuples or bound the failed tuples separately.

Given the supports the 372 signs are independent before selection. For $t>0$, the exponential moment of the off-diagonal quadratic form is at most its Gaussian counterpart. Replace signs one by one, conditioning on the others, by $\cosh u\le e^{u^2/2}$ since the quadratic form is affine in each sign. Diagonalizing the Gaussian form gives a log moment at most $t^2F^2/(1-2tL)$ when $2tL<1$. For an eigenvalue $\lambda$ use $-\log(1-y)-y\le y^2/[2(1-\max(0,y))]$ at $y=2t\lambda$ by integration, and sum using zero trace. At $t=\sqrt x/(F+2L\sqrt x)$ the tail at $2F\sqrt x+2Lx$ is at most $e^{-x}$ for $F>0$. If $F=0$ the form vanishes. Take $x=150$. After the same 26 and 1.009 factors, the joint upper bound on $W_z>1100000000$ in the test class is below $2^{-211}$.

On a passing nonce $z=32h+u$ coordinatewise with $u$ the low digit. Using $10(z-u)^2\le11z^2+110u^2$ and the two energy bounds gives $H\le1300000$ for the packed high digits. [Lean verifies this implication](Joint.lean). Use the [binary and alignment charge](../extension/notes.md) $C\le49152$. For two T3 groups require the partial-opening energy $P\le650000$, for three groups $P\le600000$. Either choice yields $U+T+H+P+C\le24200000$. Alternatively, skip the Gram and partial tests if the combined residual $H+P+C$ is at most 2,000,000 or 1,950,000 respectively.

Allow at most $2^{-245}$ additional uniform exceptional mass after selection for separately proved tests. Conservatively the total exceptional mass is below
$$
 2^{-202}+2^{-204}+2^{-211}+2^{-245}<2^{-201}.
$$
This allowance cannot be used for unproved events. Using the [earlier eighth-moment transfer](../extension/notes.md) gives at most $2^{-175}$ in the independent ideal setup experiment. At L4 each fixed prefix below the energy threshold has probability of admission above 0.029 by the [covariance, sampler and encoding calculation](../extension/notes.md). Add $(971/1000)^{4096}$ and the L3 exhaustion term $2^{-237}$ to obtain the stated combined result.

**L4 without the histogram.** For the joint event that L3 selected a response and L4 exhausted all nonces, charge 4,096 potential L3 tuples by union bound in place of 26. The uniform exception is below $2^{-193}$. In the same model of at most $2^{23}$ independent scalar addresses the likelihood ratio per address is $1+X$ with $\mathbb EX=0$, $|X|\le1$ and $\mathbb EX^2<2^{-31}$. The full likelihood ratio has tenth moment bounded by
$$
 (1+1013\cdot2^{-31})^{2^{23}}<e^4<64.
$$
Hölder gives ideal exceptional mass below $2^{-173}$. Adding $(971/1000)^{4096}$ gives less than $2^{-172}$. This variant gives no L3 exhaustion estimate. Both variants use the existing proof format.

## Missing steps for the requested result

The analysis removes the old support-distance test and permits repeated or linearly combined rows. For arbitrary fixed roots it still needs a bound on the mass outside the joint digit comparison, T3 group ranks, residual allowance, and L3 admission region or other ways to handle those cases. The [aligned root](../compression/examples.md) illustrates why revealing all earlier products is too strong. Even if L3 and L4 were closed, L5 and the terminal step would remain. The scope of the software and the hand proof is recorded [separately](review.md).
