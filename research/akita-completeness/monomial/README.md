# Fourier bounds for products that move together

In a [T1 window](../reverse/README.md#tests-before-observing-the-target), fix the earlier observations and **all** active target multipliers. Consider the uniform affine law of the retained T1 words or a restriction obtained by holding further whole products fixed. Work on the original one-proposal law. All new costs below are mean absolute character biases for one physical output and one nonzero character supported on up to twelve words. This is an estimate of the behavior of the honest prover at the existing proof size.

Two tests allow arbitrary offsets, even when picked from the setup.

1. **At most four retained halves on one line.** Suppose that on one large component there is a line moving at most four retained halves in total, all nonzero multipliers on the line being monomials relative to one of them. An interior counts twice. Choose the line from the directions and average on parallel cosets. The mean absolute bias including this choice is below $2^{-197}$. This covers an interior and an endpoint, two interiors, or an interior with both endpoints.
2. **Several directions.** For a fixed list of $L$ directions of scalar dimension at least $D$ on $N$ varying scalar words, the mean bias is at most $L\,448^N/q^D$. This covers every contraction on $t$ large dimensions, $1\le t\le8$, with $h\le7t/2$ varying halves if the coefficient matrices in some interior bases on each sign consist only of monomials and zeros. It gives less than $2^{-1568}$ for each $t$ including the choices below. In particular this includes three whole interiors on two components of rank one each.

These tests do not allow an additional linear phase with an arbitrary, tape-dependent frequency. For example, exposing only some multipliers can introduce such a phase. Use the [paired test](../paired/README.md) in its stated range in that setting.

## How the setup enters

For a fixed character, each scalar word contributes
$$
 h_a(x)=\psi(a\cdot D(x)), \qquad a\in F^8,\quad F=\mathbb F_q,\quad q=2^{32}-99,
$$
up to a constant phase and an input translation. Here $D(x)$ gives the ordinary digits of $99+x$ for $0\le x<q$. Use the [canonical interval](../excess/argument.md#the-digit-spectrum). The original setup makes $a$ uniform. Coefficients in different retained halves are independent on this law.

Within a half the [packing](../law/prefix.hpp#L10) has the following property. All octets are independent if the character uses both small components. With just one component they come in independent pairs $a,\sigma a$, with $\sigma^2=-1$ in $F$. To check the pairing use the three-coordinate map $(I-\sigma J)u+(I+\sigma J)v$ with $J$ the reversal, as in the [earlier packing proof](../affine/argument.md#one-exceptional-event-for-all-these-spaces). The second matrix equals $\sigma J$ times the first. The first is invertible. Taking duals gives the matching of the three coordinates, and the singleton has the same scalar relation. The second triple in that formula is already reversed. In the raw input order to [pack](../law/prefix.hpp#L34), the coefficient at $j+64$ is $\sigma$ times the coefficient at $j$ for $0\le j<64$. [The basis test](packing.cpp) checks all 128 columns for each sign. The stride of 256 between digits preserves the matching of positions across all eight digits. These properties hold before observations. We will apply them to majorants that no longer read the chosen offsets.

## Four factors on a line

Use normalized Fourier coefficients. [The scalar estimates](spectrum.md) give the following uniform bounds for any fixed frequency $\xi$. Here $p_a$ is a particular approximation to $h_a$ with selected Fourier magnitudes, and the $L^2$ norms on functions use normalized counting measure.
$$
 \mathbb E_a|\widehat h_a(\xi)|\le 434/q,\qquad
 \mathbb E_a|\widehat p_a(\xi)|\le68/q,\qquad
 \|p_a\|_2\le 1+1/5000,\qquad
 \mathbb E_a\|h_a-p_a\|_2\le193/1000.
$$

Consider the product of $m$ functions $h_{a_i}(\lambda_i x+b_i)$ on one uniform scalar, where $1\le m\le4$, the nonzero slopes $\lambda_i$ are fixed and the octets are independent. For each set of octets let $Z$ be the largest absolute mean over all offsets. For $m\le3$, Fourier inversion and the triangle inequality give
$$
 Z\le\sum_{\sum_i\lambda_i\xi_i=0}\prod_i|\widehat h_{a_i}(\xi_i)|.
$$
The offsets have disappeared. There are $q^{m-1}$ terms, so $\mathbb E Z\le434^m/q<1/50$.

For four factors replace the first two by $p_{a_1},p_{a_2}$, at the same shifted arguments. The first replacement costs at most $\|h_{a_1}-p_{a_1}\|_2$ since the others have modulus one. For the second use Cauchy–Schwarz with $\|p_{a_1}\|_2$. These costs are independent of the offsets. The other two factors are still unit functions. Expanding the new mean in frequencies gives
$$
 \mathbb E Z\le
 \frac{193}{1000}\left(2+\frac1{5000}\right)+\frac{68^2\,434^2}{q}<\frac35.
$$
Only two factors were replaced. Replacing more would require further control of products of approximations.

A monomial in $F[X]/(X^{1024}-\eta)$, $\eta^2=-1$, permutes the 1,024 positions with scalar weights including any wrap. The two halves of an interior on one varying sign are proportional up to translation. Thus the mean on the line is bounded by a product of 1,024 variables $Z_j$, one per independent coordinate of the line. For each $j$ its octets are from distinct halves. Across the $Z_j$, each independent setup input, counting a matched pair as one input, occurs at most twice. Therefore
$$
 \mathbb E\prod_j Z_j\le\prod_j(\mathbb E Z_j^2)^{1/2}\le(3/5)^{512}.
$$
For the first inequality integrate one independent input at a time. Apply Cauchy–Schwarz to the at most two functions using it, introducing a constant one if needed. Each becomes its conditional root mean square. Repeat, squaring this root at the next integration. The second inequality uses $0\le Z_j\le1$. No claim of independence between all 1,024 coordinates of the *setup* is needed.

For a fixed assignment the envelope depends on the target octets alone. Include the indicator selecting it and drop that indicator only after the bound. Sum over both signs, four sizes, at most $16^4$ ordered half choices and at most $(1024q)^3$ monomial ratios relative to the first. This is fewer than $2^{180}$ choices and gives the stated $2^{-197}$.

## A list of affine directions

For a fixed direction $W\subseteq F^N$ of dimension at least $D$, the absolute mean on any translate of $W$ is at most
$$
 \sum_{\xi\in W^\perp} \prod_{j=1}^N|\widehat h_{a_j}(\xi_j)|.
$$
The [matched coefficient estimate](spectrum.md#two-logical-sides) bounds each independent pair's expectation by $(448/q)^2$ and each singleton by $448/q$. Since $|W^\perp|\le q^{N-D}$ this proves the claimed list bound by summing over directions. The list may depend on the fixed request and independent coins. A tape-dependent choice must be covered by that list.

For the second application, use the earlier endpoint-increment test first. Hence the interiors span the whole rank on both signs, a property preserved when more whole products are fixed. Taking interior coordinates as bases shows that the scalar dimension is $1024t$. The $h$ halves give $1024h$ words. Each of the nine rows uses at most $t$ coefficients over the two signs combined. Each coefficient has at most $1+1024(q-1)<2^{42}$ choices. Allow $2^{80}$ more choices, enough for the original, fixed and remaining row masks, both interior basis masks, the two ranks, and the number of halves. For a fixed $t$ the bound is
$$
 \frac{2^{80+42\cdot9t}\,448^{1024\min(16,\lfloor7t/2\rfloor)}}{q^{1024t}}<2^{-1568}.
$$
This argument uses the entire affine image and does not require the monomial shifts on different signs to coincide.

The integration over physical rows and actual selected histories is the [earlier mean comparison](../residualrank/README.md#charging-the-comparisons). Together the two new estimates cost below $2^{-99}$ in probability, using ten possible physical rows, norm below $2^{94}$ and the early selection factor $1.003291$. They do not estimate the costs of directions outside the tests.

## Verification

Run `bash monomial/check.sh` from the research directory. [Reuse.lean](Reuse.lean) proves the two-use Cauchy–Schwarz argument by induction on a finite product. [Shrink.lean](Shrink.lean) verifies the two replacements, the final scalar inequalities and the short frequency relation. The [eleven declarations](axioms.log) use only the standard three axioms. The analytic Fourier estimates, integer calculations and transfer to the protocol also use written arguments. [The second calculation](controls.log) raises an integer-encoded polynomial to the eighth power without truncation, checks the pairing and rotation indices and exercises odd and even cycles.
