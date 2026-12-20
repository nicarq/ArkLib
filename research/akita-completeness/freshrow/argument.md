# A comparison using one or more opening rows

## The experiment

Use [the corrected block layout and the one-proposal experiment](../sharedtail/block14.md#a-test-on-the-root-before-setup). Write $q=2^{32}-99$, $K=\mathbb F_{q^4}$, $Q=|K|$. Setup $U$ consists of independent uniform big entries before selection. The ten T2 rows use disjoint parts of this tape. Keep the setup-independent earlier coins fixed and average over the fresh 12-coordinate point $\rho$ in $K$ and over $U$.

Choose a nonempty set of $m$ rows among 66–95 before setup. For each selected row $r$ take any subset $J_r$ of indices whose 11 slots $[16768+11j,16768+11(j+1))$ lie wholly inside $[256r,256(r+1))$. Let $J$ be their union. Expose $z=T_0[\{0,\ldots,709\}\setminus J]$. This includes the boundary images. At fixed $z,\rho$ all unselected opening rows used in block 14 are fixed. The selected values $v(U)$ lie in $V=K^{128m}$. They have the [actual digit layout](../moving/points.hpp#L87). Let $Y_v(U)$ be the ten small outputs computed with their slots replaced by the encoding of $v$. All other slots retain their values. At fixed $z,\rho,v$ this is an affine map on the setup fiber.

We compare a nonnegative function $f$ of the outputs, bounded by $M$ with normalized Fourier norm $\|\widehat f\|_1\le L$, to its mean on the uniform field grid. Expand
$$
 \mathbb E_U f(Y_{v(U)}(U))=
 \mathbb E_{v\text{ uniform}}\sum_{\chi\in\widehat V}
 \overline{\chi(v)}\,\mathbb E_U[\chi(v(U)) f(Y_v(U))].
$$
This identity also holds conditional on $z$. It uses character orthogonality, with $v$ on the right independent of the original tape.

## Why the exposure cap disappears

For $\chi=1$ restore the marginal law of $U$ by averaging out $z$ **before** bounding the term. For each nontrivial output character $\lambda$ put $H(U)=\mathbb E_v\lambda(Y_v(U))$. Then
$$
 \mathbb E_U|H(U)|^2=|V|^{-1}.
$$
In the double sum over $v,w$ the unselected slots cancel pointwise. For $v\ne w$ some packed small entry of the difference is nonzero, by digit recomposition and [invertibility of packing](../law/prefix.hpp#L32). Its coefficients have magnitude at most 30, so [it is a unit](../retained/argument.md#scope). The ten matching small tape entries are independent and uniform on the restored setup. Hence the output difference is uniform on the ten outputs. For each off-diagonal pair translate the tape so that the difference moves by a vector on which the character differs from one. The sum is multiplied by this scalar and must vanish. [shiftedSum, pairOrthogonality, offsetEnergy and offsetBound](FreshRow.lean) check the comparison given the translations and unit phases.

Cauchy–Schwarz now costs at most $Lq^{-256m}$ above the uniform mean. This holds at every fixed point. It permits arbitrary linear rank in the exposed part. The independently replaced opening is essential. The same computation using the actual $v(U)$ as an independent variable would be invalid.

## Two projections of the relations

For $\chi\ne1$ work on a fixed fiber again. Write $T_0[J]=b+C$, meaning uniform on that affine space of scalar words. Put $D=C^\perp$ in the ordinary coefficient pairing. Both $C$ and $D$ are determined by the root. A nonzero member of $D$ expresses a dependence after exposure. The support of a member can be counted in whole big images or in selected rows containing them.

After Fourier expanding $f$, fix $v,\lambda,\chi$. The extra linear phase from $Y_v$ averages to zero on the kernel of the map to $T_0[J]$ unless it descends to a linear phase on these images. In the latter case, up to a constant phase the integrand factors as $\prod_j h_j(t_j)$ on $b+C$. Each $h_j$ is a product of unit-modulus one-word phases from the opening. The extra phase can be absorbed in their linear frequencies. Fourier inversion on the full product and averaging on the affine space bounds its modulus by
$$
 \sum_{\eta\in D}\prod_{j\in J}|\widehat h_j(\eta_j+\xi_j)| ,
$$
where $\xi$ accounts for any translated linear frequencies. No field independence is assumed on the fiber.

Choose two disjoint sets $A,B\subseteq J$ so that projection onto each is injective on $D$. The empty sets work for $D=0$. The sum of the squares of the product of the factors indexed by $A$ is at most one. Indeed the points in that projection are distinct even after translation, and the full sum is one by Parseval. The same holds on $B$. Taking suprema on the remaining indices and applying Cauchy–Schwarz leaves exactly the old word bounds on $J\setminus(A\cup B)$. See [injectiveMass and dualSlice](FreshRow.lean). These are losses only in the estimate. The prover uses every position.

For instance, in every row choose two disjoint pairs of interior images. Give the two members of each pair the same setup coordinate and all other labels distinct coordinates in order. There are 650 labels, enough to determine the first 640 positions. In one selected row the two pair differences generate the relations over the big ring. Take one member of each pair on each side. This leaves 18 or 19 full images despite dependencies in every row. The [single-coordinate encoding](../retained/argument.md#examples) uses one base-128 digit per such root row.

### Two lost dimensions with arbitrary support

This gives a sufficient test requiring no minimum support. On a single selected row let $d$ be the sum of the two big CRT dimensions of $D$. If $d\le2$ we can always leave at least 18 full images. In particular the result applies when the 710 observation rows have rank at least 709 in each factor. Every relation after exposure lifts to a relation on those 710 rows, and projection cannot increase dimension. The [two-factor convention](../frequency/argument.md#observations-and-ranks) applies to whole observed images.

Choose a set $A$ of at most $d$ image indices identifying a relation, by taking the union of information coordinates for the two factors. If the complement also identifies it, choose $B$ there in the same way. Otherwise expose the images in $A$ and restart on the remaining images of this row. The new relation space is precisely the projection of $D$ onto that complement. Indeed a functional vanishing on the kernel of the extra observations factors through those observations, so it can be completed to an old relation. The reverse implication is immediate. The dimension sum thus drops by at least one. At dimension one we need at most two further images, either two projections or one more exposure. Thus even in the restart case we lose at most four images. The unrestricted exposure comparison is what makes this restart possible.

## A bound uniform in which images are lost

Reuse the [nine digit differences, triangular change of variables and removal of the wrap translation](../sharedtail/block14.md#pricing-the-nontrivial-characters) on the remaining whole images. Each row gives 16 groups of eight types. For one type its majorant summed over nonzero character values is a nonnegative $\gamma$. Orthogonality gives
$$
 \gamma(\rho)=Q\Pr_\nu[P_\nu(\rho)=0]-1 .
$$
Here $P_\nu$ is the multilinear extension on twelve bits of the table of independent three-point indices $\nu$, or of $\nu(h-1,i)-8^8\nu(h,i)$ for the wrap type, with absent indices set to zero. The latter map is injective by recurrence. Either table has entries in the same alphabet $\{a-8^8 b:a,b\in\{0,\pm1\}\}$ of size nine.

Discard the event that some coordinate of $\rho$ is a root of a nonconstant linear interpolant between two alphabet elements. Its probability is at most $b_0=12\cdot9^2/Q$. Write $G$ for the remaining points. Every univariate nonconstant factor of a nonzero table polynomial has its root in this list. Indeed multilinear factors use disjoint variables. Fix all other variables to a Boolean assignment on which their product is nonzero. The two resulting entries give the required interpolant. This argument uses the full Boolean table, including the absent positions.

On $G$, if there is at most one irreducible factor depending on two or more variables, [Lemma 3](../columnlaw/eqweights/eqweights.md#4-zeros-of-multilinear-polynomials) bounds $Q\Pr[G,P_\nu=0]$ by $1+110/Q$ for a nonzero polynomial. For more such factors use the union bound from the same lemma, at cost at most 12 extra. Those tables have rank one across some split whose smaller side has $a=2,\ldots,6$ bits. It follows that
$$
 \mathbb E[1_G\gamma]\le b_0+110/Q+(Q-1)\Pr[\nu=0]+12\Pr[\text{such a split}].
$$
The $b_0$ restores the lost part of the subtracted one. [restrictedAverage](FreshRow.lean) checks this comparison. We never claim the coordinates stay independent after deleting points.

With $n$ retained images each type has total atom cost $T=13376n$ millibits. Each single index costs at most 96 in the lower-cost table. [bounds.py](bounds.py) checks the 512 word corners and the slot counts for **each image separately**. Define $u(t)=2^{-\max(0,\lfloor t/1000\rfloor)}$. For a prescribed table the probability is at most $u(T)$.

* For $a=2$, a nonzero column gives one of at most $9^4$ directions. Fixing this direction forces the table into a subspace of dimension at most 1,024. At most that many input coordinates need be specified to determine the rest. This costs at most $9^4u(T-96\cdot1024)$ per split.
* For $3\le a\le6$ choose a nonzero pivot among 4,096 entries. Its row and column determine a rank-one table. Each entry of the cross reads at most two input indices. After revealing these at most $2(2^a+2^{12-a}-1)$ indices, every remaining index is prescribed by injectivity. Union over the pivot positions. This step applies without a regular spacing assumption even in the wrap case.

Multiply each bound by $\binom{12}a$, overcounting balanced splits. Write $g(n)$ for 128 times the resulting upper bound on $\mathbb E[1_G\gamma]$. Thus $g(n)$ controls the sum for a row. The earlier singleton-split estimate was sensitive to the positions lost. Removing the short list of points avoids that loss.

## One selected row

The nontrivial characters contribute at most $L(\prod_j(1+\gamma_j)-1)$ in absolute value by the triangular comparison, with 128 factors. The difference of the true and independently replaced nonnegative means is also at most $M$. The [product cap](../sharedtail/SharedTail.lean) then gives an averaged error at most $(M+L)g(n)$ on $G$. Restore the setup for the independently replaced term as above. With the notation below the reached upper bound is
$$
 \frac{251}{250}\left(b_0+\frac{B+Lq^{-256}+(M+L)g(n)}{f(150000)}\right).
$$
When $n=18$ this rounds upward to 17 ppb. The same test with 17 images costs 281 ppb.

## When a relation needs many rows

Take all 671 interior indices in the 30 rows, with sizes $N_r$ of 22 or 23. Let $h$ be a lower bound on the number of rows touched by **every** nonzero member of $D$. After the two projections let $n_r$ be the counts retained. Different character supports allow two different estimates.

1. If $\chi$ is nontrivial on fewer than $h$ rows, the Fourier factors in all other rows are point masses at prescribed frequencies. Two contributing indices would differ by a nonzero relation confined to the active rows. Hence there is [at most one summand](FreshRow.lean) by `uniqueCompatible`, and we can keep all $N_r$ when bounding the factors. The product bound restricted to this class is at most the full product minus one.
2. Otherwise use the two projections. For each active row the sum over its nontrivial opening characters is bounded by its own product minus one. This subtraction is valid because the all-zero character has majorant exactly one before and after removing wrap translations. The total uses only monomials involving at least $h$ distinct factors among the $30\cdot128$ retained-layout factors, since every active row contributes at least one. These estimates are at a **common** point $\rho$.

On $G$ discard points where the sum of the retained-layout $\gamma_j$ exceeds $p$ for $0<p\le1$. Markov costs at most $\sum_r g(n_r)/p$. Else the large-support sum is at most $3p^h$ by [productTail](FreshRow.lean), expanding $\prod_j(1+\gamma_j/p)\le e$. The error from both classes is at most $M$ and at most the sum of the two estimates. Apply $\min(M,a+b)\le\min(M,a)+b$ and use the product cap on the first class only. Since all discarded events depend on the point alone, averaging out $z$ remains valid. This gives
$$
 \frac{251}{250}\left(b_0+\frac{\sum_r g(n_r)}p+
 \frac{B+Lq^{-256}+(M+L)\sum_r g(N_r)+3Lp^h}{f(150000)}\right).
$$

In particular suppose **any** $d$ image coordinates identify a relation. Then every nonzero relation uses at least $672-d$ images. Fill the largest rows first to lower bound $h$. Choose $2d$ removed positions to balance the remaining counts, then split them in half for the projections. For $d=140$, 23 rows hold at most 517 images, so $h\ge24$. The 391 retained images leave 13 in 29 rows and 14 in one. With $p=1/32$ this gives 20 ppb. A sufficient algebraic example is a dual code in each CRT factor of dimension at most 140 for which any 140 coordinates identify the word. The dimension bound alone does not imply this property. At $d=141$ this particular bound rises to 1,021 ppb.

## The score test

Let $v_2=113293440$ be the grid variance of $Z$, from $80$ cells each with 32 weight-three and 96 weight-six centered digit squares. Use
$$
 f(z)=(z^4-6v_2 z^2+3v_2^2)^2.
$$
For $|z|\ge150000$ this is at least $f(150000)$ since $150000^2\ge6v_2$. [scoreIdentity, scoreMajorizes and reachedTail](FreshRow.lean) check expansion, monotonicity and selection on a good event. The grid expectation uses binomial convolution of independent centered squares and the expansion $z^8-12v_2 z^6+42v_2^2 z^4-36v_2^3 z^2+9v_2^4$. Take $B$ equal to that expectation times $q/(q-99\cdot1280)$ for the omitted representatives. With $P(t)=(t^4+6v_2t^2+3v_2^2)^2$ take
$$
 M=P(3\cdot80\cdot224\cdot43),\qquad L=P(3\cdot80\cdot224\cdot1200)
$$
by the [digit Fourier estimate](../excess/argument.md#the-digit-spectrum) and convolution. Apply the [first-passing comparison](../sharedtail/README.md#the-shared-probability-calculation) once at the end. The resulting estimates concern one observable of the ten outputs. They imply no independence from the rest of the trial.

## Literature used

The [IACR Graphify record](graph.json) stores the queries, matched claims, pages, snapshot and checked PDF digests. [Leftover Hash Lemma(s) Over Cyclotomic Rings](https://eprint.iacr.org/2025/1080), [Corollary 3 on page 20](http://192.168.1.112:8765/v1/papers/2025/1080/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=20), suggested comparing collisions after replacement. [A Spectral Theory of Local-to-Global Leakage](https://eprint.iacr.org/2026/2571), [page 8](http://192.168.1.112:8765/v1/papers/2026/2571/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=8), suggested retaining only compatible Fourier frequencies. [Fourier duality in the Brascamp–Lieb inequality](https://arxiv.org/abs/2011.13762) provides broader context. The two projections here use just finite Parseval and Cauchy–Schwarz.

[Linear secret sharing with noisy leakage](https://eprint.iacr.org/2025/1809), [page 5](http://192.168.1.112:8765/v1/papers/2025/1809/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=5), and [matrix-space conjugacy](https://eprint.iacr.org/2026/1664), [page 6](http://192.168.1.112:8765/v1/papers/2026/1664/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=6), supplied no direct estimate for this fixed-root, shared-setup law. None of the papers is assumed to prove the Akita claim.
