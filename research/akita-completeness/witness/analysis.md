# Conditional laws at a fixed source

This note studies a step towards [Akita](https://eprint.iacr.org/2026/1983), Appendix K, equation (340). All probability statements here freeze the source, the prior transcript and all other coins apart from the current fresh challenges, unless expressly averaged over a selected response. Challenge-pool success is conditioned on. The model is a random tape at fresh nonce addresses. No transcript change or prover-side extra filter is used.

## Concrete scope

For the filtered degree-128 family write $d=128$, $w=31$, $\alpha=0.48$, $\delta=0.00091$ and $g=(1+\delta)w=31.02821$. The [first calculation](../proof.md) gives $A\subseteq O\subseteq C$, $|A|/|C|\ge\alpha$, $|O|/|A|\le1+\delta$ for the accepted, ideal outer and unfiltered signed shells. It gives mean zero and covariance at most $(g/d)I$. The [configuration](input/config.rs#L48) and [stream law](../refs/stream.rs#L10) specify the relevant branch. This does not cover a truncated rank sampler. All constants below concern the D128 filtered case.

[history.py](history.py) reads the unique 30-variable row in the [schedule artifact](input/fp32_dense.aks), checks its geometry against the [catalog](../refs/schedule-catalog.tsv), and reads the selected caps. This is one published implementation profile. Its row is not the illustrative example in the paper.

| Stage | Physical coefficients | Positions | Blocks | Cap $S$ | Source energy inferred from planner |
|---|---:|---:|---:|---:|---:|
| L4 | 32,768 | 256 | 8 | 776,026,197 | 23,696,384 |
| L5 | 16,384 | 128 | 7 | 1,457,283,367 | 44,498,944 |
| Terminal | 16,384 | 128 | 5 | 1,135,350,370 | 34,668,544 |

The inferred value is the unique integer $M$ with $S=\lceil(103/100)(40/39)w M\rceil$ in [the planner](../refs/response_model.rs#L190). It is a comparator, never used as a bound on an actual witness. The [acceptance predicate](input/fold_grind.rs#L454) at L4 and L5 uses the balanced interval $[-2080,2015]$ and the energy cap. The terminal has an additional payload budget.

## A variance bound that keeps shared challenges

Let $L_i$ stack the integer negacyclic convolution maps for the physical polynomials in source block $i$, zero-padding exactly as scheduled. For independent $c_i$ uniform on $A$ put $z=\sum L_i c_i$, $G_{ij}=L_i^\top L_j$, $E_i$ the sum of squares of block $i$, and $E=\sum E_i$. Every column of $L_i$ has squared length $E_i$. The code checks $w m\max |s|<q/2$ for $m$ blocks. This rules out field wrap for both the linear and the residue calculation.

Write $X=\|z\|^2$. Then $\mathbb E X\le gE$ and
$$
\operatorname{Var}(X)\le V=
\frac{2w(w-1)}{\alpha d(d-1)}\sum_i\|G_{ii}-E_iI\|_F^2+
4(g/d)^2\sum_{i<j}\|G_{ij}\|_F^2 .
$$

For the diagonal part, subtract $wE_i$ before squaring since every challenge has exactly $w$ unit entries. Under the full shell, independent signs leave only identical unordered pairs in the square of the off-diagonal sum. Their joint inclusion probability is $w(w-1)/(d(d-1))$. The second moment around this fixed center upper-bounds the variance after conditioning, at cost at most $1/\alpha$ for that single block. Different diagonal terms are independent. The pair terms $c_i^\top G_{ij} c_j$ have zero covariance with each other for distinct unordered pairs and with each diagonal term. In each mixed product at least one independently negatable block occurs once. Apply the covariance upper bound to each of the two independent challenges in the squared pair term. No coefficient independence is assumed after filtering.

For $u=S-gE>0$, Cantelli gives $\Pr[X>S]\le V/(V+u^2)$. This follows by bounding the second moment of $X-\mathbb EX+V/u$ on the tail. Take the better of this and $\min(1,gE/S)$. [history.py](history.py) computes all Frobenius norms from the first row of each negacyclic Gram block using exact integer multiplication. The [tests](test_witness.py) compare this to direct sums and exhaust a small unfiltered variance identity.

## Encoding bound

For any $t>1$ and signed coefficient row $v$ of one block, the unfiltered moment is the mean over supports of the product of $\cosh(v_j\log t)$. Expand each factor as $1+h_j$ with $h_j\ge0$. Inclusion probability for a prescribed subset of size $r$ is at most $(w/d)^r$. Hence the moment is at most
$$ M_t(v)=\prod_j\left(1+\frac wd\left(\frac{t^{v_j}+t^{-v_j}}2-1\right)\right). $$
For this tail bound alone we pay $\alpha^{-m}$ for filtering. Each ring position $a$ has $d$ scalar rows with identical absolute coefficient multisets per block. A union bound for either sign and all positions is
$$ q_{\rm enc}\le d(t^{-2016}+t^{-2081})\alpha^{-m}\sum_a\prod_i M_t(s_{ia}). $$
This uses the actual asymmetric overflow endpoints. All evaluations use rational $t$ and round upper bounds upwards. The admission probability $p$ is at least $1-q_{\rm enc}-q_{\rm energy}$. Some sources give a vacuous lower bound. This certificate does not presume a Gaussian law.

## Selection

Suppose a fresh trial constructs the tuple with probability $s$, then passes with conditional probability $p>0$. For an event $B$ write $r=\Pr[B\land\mathrm{pass}\mid\mathrm{constructed}]$. For $N>0$ iid attempts, the probability of selecting a passing response in $B$ is $sr\sum_{i<N}(1-sp)^i$. Conditional on some success this gives $r/p$. The exhaustion probability is $(1-sp)^N$. [Transfer.lean](Transfer.lean) proves cancellation of the finite sums, given the geometric masses. The iid law requires fresh independent oracle messages and the stated retry behavior.

When decomposing each challenge into its global sign and an unsigned representative, an orbit with twice as many successful sign choices is twice as likely after selection. Averaging the within-orbit conditional probabilities uniformly is invalid. Selection can change every coordinate marginal even when $p$ is close to one.

## Low-digit distribution without a Gaussian approximation

Let $R$ be negacyclic rotation and $v$ one signed row. For $1\le k<32$ define
$$ f_v(c)=\cos(2\pi k\langle v,c\rangle/64),\qquad
U(v)=\left(d^{-1}\sum_j|\cos(2\pi k v_j/64)|\right)^w. $$
Then $|\mathbb E_C f_v|\le U(v)$ by averaging signs first and applying the arithmetic-mean bound on normalized elementary symmetric means to the absolute cosines. For completeness, at fixed sum, replacing a pair of nonnegative entries by their average preserves the linear terms and increases their product in the elementary symmetric polynomial. Iterating to equality yields the bound. Negation closure kills the imaginary part on all three sets.

Average $Y=K^{-1}\sum_{a=0}^{K-1}f_{R^a v}$ with $K=8$. The ideal set $O$ is invariant under rotation, so $\mathbb E_O f_v=\mathbb E_O Y$. This step only uses symmetry of $O$. The actual rounded filter can break that symmetry. On $C$, product-to-sum gives
$$ \mathbb E_C Y^2 \le H(v)=\frac{1}{2K^2}\sum_{a,b<K}
\left[U(R^a v-R^b v)+U(R^a v+R^b v)\right]. $$
The density $1_O/\Pr_C(O)$ has variance at most $\alpha^{-1}-1$ under $C$. Subtract its mean and apply Cauchy–Schwarz to the change of measure. Going from $O$ to $A$ changes any expectation in $[-1,1]$ by at most $2\delta$ by the set ratio. Therefore
$$ |\mathbb E_A f_v|\le B_k(v)=\min\{1,\ U(v)+\sqrt{(\alpha^{-1}-1)H(v)}+2\delta\}. $$
The upper bound is unchanged by signed negacyclic rotation, reversal, or a global sign. This lets the program evaluate a representative polynomial per ring position. Arbitrary coordinate signs would not preserve this argument. The reversal changes the direction of the shifts in the sum but preserves each absolute-cosine sum.

For a fresh response row, by independence of the **blocks**, every nonzero Fourier coefficient except parity is bounded by $\eta=\max_{a,k}\prod_i B_k(s_{ia})$. Negative frequencies give conjugates. The implementation [residue.py](residue.py) uses a checked fixed-point cosine enclosure, integer powers and upward square-root rounding. It never raises the acceptance loss to the number of blocks for this estimate.

For $h(x)=\operatorname{bal}_{64}(x)^2$, the mean is $341.5$. Its normalized discrete Fourier coefficients at nonzero $k$ are $(-1)^k/(2\sin^2(\pi k/64))$. Apply the cyclic second difference to $h$ to see this, since the result is $2-128\mathbf1_{x=32}$. The signs align at 32, so the absolute nonconstant sum is $1024-341.5$. The parity term alone costs $1/2$. Consequently
$$ \mathbb E h(z_j)\le342+682\eta,\qquad
\mathbb E[h(z_j)\mid\mathrm{selected}]\le\min(1024,(342+682\eta)/p). $$
This intentionally makes no parity mixing assumption. For example a single source polynomial with all entries $-32$ gives residue 32 everywhere under every weight-31 challenge, provided there is no field wrap.

For two digits write $z=r+64u$. After selection let $L$ upper-bound the expected packed low energy. Since each complete eight-coordinate group has weights $1,2,2,2,1,2,2,2$ by (22), multiply the preceding uniform per-coordinate bound by $7n/4$ for $n$ low entries. No exchangeability is needed. The packed high energy has conditional expectation at most
$$ (\sqrt{2S}+\sqrt L)^2/4096 $$
by the triangle inequality in the weighted random-vector $L^2$ norm and the pointwise response cap. This proves a first-moment statement for the selected Z component. Conditioning on a next stage or raising a failure probability to a retry count needs more information.

## Excluding specific low planes

Over $\mathbb F_2$, every challenge evaluated at $X=1$ equals one since the weight is odd. Thus the sum of the low digits in each output ring modulo two is fixed before sampling. It equals the sum of the matching source coefficients over all blocks and ring entries modulo two. One odd position excludes every globally all-even output pattern.

There is also a bound on the mass of any **specified** complete low plane. Reduce the source polynomial matrix modulo $(2,X+1)$ and let its binary rank be $r$. A corresponding minor is invertible in $(\mathbb Z/64)[X]/(X^{128}+1)$. Indeed the ideal $(2,X+1)$ is nilpotent here since modulo two $(X+1)^{128}=0$, and an element congruent to one modulo this ideal has a finite geometric inverse. Freeze all challenges outside the pivot columns. The prescribed low plane gives the residue of the response modulo 64, hence determines those $r$ challenge polynomials uniquely modulo 64. The alphabet $0,\pm1$ injects into these residues. The conditional selected probability is at most $1/(p |A|^r)$. This also controls a union of $J$ named planes by multiplying by $J$.

For a prescribed **full** response the same bound holds with any certified lower bound on the column rank over $\mathbb Q[X]/(X^{128}+1)$. This is a field by Eisenstein at 2 after translating by 1. [mass.py](mass.py) specializes $X$ to 3 modulo 257, where $3^{128}=-1$. A nonzero minor in this image certifies a nonzero minor in the field by first working in the integral quotient. The original integer identity is available because the wrap guard holds. This technique bounds small sets of structured outcomes. There may be exponentially many high-energy digit patterns.

## Checks on synthetic physical inputs

The two fixtures are independent deterministic arrays derived from SHAKE256, with amplitudes 16 and 33 respectively. Their geometry, caps and zero padding follow the schedule. Neither is asserted to be an honest witness or the successor of the other. They test non-vacuity of the conditional inequalities at realistic dimensions. Every reported bound follows from the fixed arrays, without any statistical interpretation of their construction.

| Quantity | L4 fixture | L5 fixture |
|---|---:|---:|
| Source energy | 22,850,170 | 42,939,141 |
| One-attempt joint admission, lower bound | 99.22% | 98.44% |
| Worst non-parity character, upper bound | 0.000946 | 0.000946 |
| Selected mean low-digit square, upper bound | 345.34 | 348.07 |
| Expected packed Z energy after selection, upper bound | 20,272,354 | 10,776,933 |
| Positions forcing an odd coefficient sum | 122 | 63 |
| Mass of any specified selected low plane, upper bound | $2^{-1028}$ | $2^{-899}$ |

The exact evidence is in [history.json](history.json), [residue.json](residue.json) and [mass.json](mass.json). The [structured counterexample](obstruction.md) has binary rank zero at L4. These figures cannot be extrapolated to arbitrary sources.

For illustration, starting at the L4 fixture, if the remaining disjoint packed components had conditional expected total energy at most 25,000,000, the **average** probability of passing the next energy check would be at least $1-31.02821(20272354+25000000)/1457283367>0.036$. This would still omit the next encoding predicate and would average over selected histories. An average pass probability does not establish the per-prefix bound needed in (340), or a retry exhaustion guarantee. We have not established that auxiliary energy assumption.
