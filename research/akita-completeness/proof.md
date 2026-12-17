# Covariance of Akita's filtered challenges

This note proposes a computer-assisted upper bound for two fixed challenge families in the November 22 revision of [Akita](https://eprint.iacr.org/2026/1983), Appendix H and Appendix K.1. It concerns the distribution conditional on a successful challenge draw. It has no effect on the transcript or the proof size.

The calculation uses a hand proof and two integer and rational checks. Lean verifies the finite comparison in [Covariance.lean](Covariance.lean) under explicit permutation and cardinality hypotheses. The Fourier argument, the link to the actual sampler, and the concrete numerical certificates still require conventional mathematical and software review. This is a research draft.

## Claim

Let $d=64$ or $128$ and let $C_0$ consist of all length-$d$ vectors with $a$ entries of magnitude one, $b$ of magnitude two, the rest zero, with arbitrary signs. Define
$$ W=a+4b,\qquad \rho(c)=\max_{k<d}|c(e^{(2k+1)\pi i/d})|. $$
Take any negation-closed $A\subseteq C_0$ satisfying
$$ \{\rho<R-h2^{-48}\}\subseteq A\subseteq O=\{\rho\le R\}, $$
where both level sets are restricted to $C_0$. For a uniform $c$ in $A$, the proposed bounds are

| $d$ | $a,b$ | $R$ | $h$ | $W$ | $\delta$ | Safe upper multiplier $(1+\delta)W$ |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 31,11 | 18 | 600 | 75 | 0.00187 | 75.14025 |
| 128 | 31,0 | 13 | 351 | 31 | 0.00091 | 31.02821 |

Then $\mathbb E_A c=0$ and, in the positive semidefinite order,
$$ \mathbb E_A[cc^\top]\preceq (1+\delta)\frac Wd I. \tag{1} $$
In particular, if $M_c$ is real negacyclic multiplication,
$$ \mathbb E_A[M_c^\top M_c]\preceq (1+\delta)W I. \tag{2} $$
These are one-sided constants. A small upper bound on energy inflation alone does not give the same two-sided spectral deviation. Negation closure is used for the mean. The second-moment bound holds without it.

## Why the outer family is exactly isotropic

Any map $c(X)\mapsto X^v c(X^u)\pmod{X^d+1}$ with $u$ odd is a signed coordinate permutation. It preserves the shell. It also preserves $O$ because the odd powers permute the odd roots and the monomial multiplier has unit magnitude. Here $\gcd(u,2d)=1$ since $d$ is a power of two.

Monomial shifts equate all diagonal second moments on $O$. Their sum is $W$. For distinct zero-based indices $i,j$, put
$$ g=\gcd(d,|i-j|),\quad u=1+d/g,\quad v=(1-u)i. $$
The integer $d/g$ is even and $(j-i)/g$ is odd. The exponents $ui+v$ and $uj+v$ are $i$ and $j+d$ modulo $2d$. Thus this bijection preserves entry $i$ and negates entry $j$. The sum of $c_i c_j$ on $O$ is zero. The exact check tests all ordered pairs in both dimensions. This proof needs no assumption that the rounded filter preserves these permutations.

For any real $x$, all summands in $\sum_{c\in O}\langle c,x\rangle^2$ are nonnegative. Discarding $O\setminus A$ can only decrease the sum. Division by $|A|$ costs at most the factor $|O|/|A|$. The Lean theorem FilterEstimate.covariance proves this implication and the diagonal and cross-term identities.

## Bounding the cost of conditioning

For $c$ uniform on $C_0$, write $X=c(e^{\pi i/d})$. Every odd frequency has this marginal law by the same odd-power permutation. Conjugate pairs have equal absolute value. There are exactly $d/2$ pairs, regardless of the continuous Fourier integral used later.

A point in $O\setminus A$ must have at least one frequency with modulus in the closed interval $[R-h2^{-48},R]$. Given bounds
$$ \Pr_{C_0}(R-h2^{-48}\le |X|\le R)\le\beta,\qquad |A|/|C_0|\ge\alpha, $$
the union bound gives
$$ |O|/|A|=1+|O\setminus A|/|A|\le 1+d\beta/(2\alpha). \tag{3} $$
This uses neither independence among frequencies nor symmetry of the rounded rule. There is no factor $R^2$ in (3) because the argument compares whole sums of nonnegative quantities.

[The annulus calculation](annulus.md) proves the proposed one-frequency bounds by a positive Fourier kernel and an exact finite grid. The following numbers round outwards. The checker uses fractions throughout.

| $d$ | $\alpha$ used | $\beta$ upper bound | Excess in (3), upper bound |
|---:|---:|---:|---:|
| 64 | 0.23491 | 0.000013710 | 0.001870 |
| 128 | 0.48027 | 0.000006773 | 0.000910 |

The displayed excess bounds follow from the exact fractions before decimal rounding. See [bounds.json](results/bounds.json).

## Why the paper's inputs satisfy the assumptions

In Appendix H.1 the integer test compares $(|U|+r)^2+(|V|+r)^2$ to $(R\,2^{48})^2$ at each representative frequency, where $U,V$ are the scaled integer sums. Each coordinate error is at most $r=(a+2b)\epsilon$. The square root of the test value is at least the true scaled magnitude and at most that magnitude plus $2\sqrt 2 r$ by the triangle inequality. Both margins satisfy $h^2>8(4(a+2b))^2$. Thus the sandwich holds for uniform table errors $\epsilon\le4$. Replacing $c$ by $-c$ flips both sums without changing the test. This last argument uses no antisymmetry of individual table entries.

[tables.py](tables.py) transcribes the integer construction from [op_norm.rs](refs/op_norm.rs) and separately encloses every sine and cosine by rational series over the full circle. It uses Machin's identity and the first omitted arctangent terms. Its sine and cosine remainders use Taylor's theorem with unit derivative bounds. The maximum error budget is one unit in each reconstructed table. The degree-64 table agrees entry by entry with [static_base.rs](refs/static_base.rs). The dynamic degree-128 implementation was transcribed, not executed. This check does not certify compiler arithmetic, optimized backends, or all implementation paths.

For $\alpha$, [certificate.py](certificate.py) converts the published degree-30 Chebyshev dual to powers of the squared magnitude and verifies its two positivity intervals by exact dyadic Bernstein subdivision. It proves $Q\ge0$ on the squared support and $Q\ge1$ from $(R-h2^{-48})^2$ to the end of the support. A Bernstein coefficient on an interval contributes a nonnegative weight, and these weights sum to one. The first 31 recomputed moments agree with each published coefficient of the moment vector. Their inner product with the power coefficients gives exactly the published expectation of $Q$. The union bound over $d/2$ frequencies therefore recovers the Appendix H.2 lower bounds for the inner subset. Both exceed the conservative $\alpha$ above.

The sampling law here is the paper's uniform random tape law. Under the filtered branch of [stream.rs](refs/stream.rs), a uniform candidate word represents each in-range signed vector once. Conditioning on the entire success mask, the accepted values are independent and uniform on $A$. This conditional distribution of the first required values is identical for every mask with enough successes. It therefore holds after conditioning only on pool success. No such full-shell assertion is made for the truncated unfiltered branch. A later nonce selected for response admission has a different law.

## Consequences for an honest response

Fix the entire previous honest transcript. Let $s_i$ be fixed integer blocks and draw fresh independent accepted $c_i$. Before modular centering, each coefficient of $c_i*s_i$ is the dot product of $c_i$ with a signed shift of the corresponding source fibre. Apply (1) to this linear form. Summing over $d$ outputs proves (2). Shared challenges across polynomials in a block cause no problem when summing squared coordinates. Distinct challenges must be independent and centered, or their cross terms must be bounded separately.

For $z=\sum_i c_i*s_i$ and the exact local source fibre $s_{i,u}$ that contributes to coordinate $u$, this gives
$$ \mathbb E\|z\|_2^2\le\sum_i (1+\delta_i)W_i\|s_i\|_2^2,\qquad
\mathbb E z_u^2\le\sum_i(1+\delta_i)(W_i/d_i)\|s_{i,u}\|_2^2. $$
Count the true multiplicities of the entries in these expressions. Centering modulo the field can only decrease squared magnitudes. If a block reuses a challenge in the same output coordinate, combine its linear forms before applying (1).

This improves the coefficient in Akita Lemma K.7 for the two specified filters. It leaves open the recursive bounds on $\|s_i\|_2^2$, local peaks, the full encoding event, the terminal payload and the retry history. Equation (340) does not follow from this result alone.
