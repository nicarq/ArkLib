# A comparison using at most 32 words of one image

This is an alternative to [the single joint price](README.md). It gives a benchmark under an additional local moment hypothesis. The hypothesis remains open for general honest inputs.

## Keep the source correction separate

Keep $W_j$ from the [pooled image price](README.md#charging-the-160-images-together). Let $Q'_j/Q_j$ be the actual to reference moment ratio from [the earlier price comparison](../directl3/images.md#separating-one-cell-from-the-rest-of-a-column), with a valid source bound on the raw draw. Use
$$
 D_*=\sum_j W_j(Q'_j/Q_j-1)_+ .
$$
The old grid uses a remainder cap of 4710. Any source alternative used with that grid must respect it. Using the actual $W_j$ needs no cutoff on any image. The argument for (1) and [`sourceMark`](Pooling.lean) give
$$
 (K-\alpha W)y\le\beta W+\beta D_*+Su,\qquad W=\sum_j W_j.
$$
Use $R_0-G$ for the collective image deviation. With $J_0$ the corresponding clipped charge,
$$
 Z\le0.001146142+\mathbb E[1_{R_2}J_0]
          +0.000036393\mathbb E[1_{R_2}D_*/U]+12.526816 X .
$$
This explains the separate image-only threshold in [the replay](prefixes.log). The source term was set to zero for that diagnostic. There is no inference that $D_*$ vanishes.

## Replace the pooled deviation by one price per image

For band $i$, use $g_i(e)=10^{-3}\sum_{k=0}^4 a_{ik}((e-4816)/400)^k$ with integers from [`COEFFICIENTS`](mixture.py). The coefficients came from a numerical search. Integer comparisons check $g_i(e)\ge P_i(e)$ at all 14,337 feasible integer energies in each band. Let $\mu_i$ be the upward-rounded mean of $g_i$ on the reference grid. For one residual image of eight digit energies $e_{ra}$ put
$$
 z_r=\sum_{a=0}^7 g_{i(r)}(e_{ra})-8\mu_{i(r)}.
$$
For a structurally zero image use zero deviation instead, since $P_i(0)\le\mu_i$. This substitution must be justified on the branch used for comparison. It is always permissible to keep the quartic on an entire comparison branch, including the zero outcome if present.

Discard $G\ge0$. Since $R_0\le\sum_r z_r$, [`collective` and `capEach`](Collective.lean) allow the charge
$$
 J_{32}=\min\left(1,\sum_r w_r F(hz_r/w_r)\right)
$$
with the same fixed weights as [before](README.md#integrating-the-comparison). The 160 weights sum to $\lambda$. The known group terms and the source and successor corrections coincide with those for $J_0$. Thus [`alternative`](Pooling.lean) permits $\min(J_0,J_{32})$ pointwise. No conditioning on which bound wins is allowed when integrating the known terms. The uncapped sum is also $\lambda$ times the expected price of one position drawn independently with probabilities $w_r/\lambda$.

## Which distribution would suffice

One image is 128 field words. Each of its eight plane energies is the sum over words of a weighted squared balanced digit of that word. The weights repeat 1, 2, 2, 2. Digits of a common word need no independence assumption. [`Test.image`](Local.lean) proves that **the uncapped polynomial** is a finite sum of functions each reading at most 32 words. One plane is additive, its polynomial uses at most four words per term, and the outer price has degree eight. [`Test.expectation`](Local.lean) transfers its expectation between finite laws agreeing on those tests. This does not assert that the price itself can be evaluated from a fixed subset of 32 words.

A sufficient condition is the following for each residual slot, on its own one-proposal experiment after removing unrelated restrictions.

* Cover the relevant mass by disjoint fibers of total mass at most one. Fix the slot's physical placement and band on each fiber before evaluating its output. Include every observation used to select it, or prove a separate domination of the selected contribution by that experiment.
* On each fiber the output is structurally zero, or every projection onto up to 32 distinct words has the product uniform field law. For affine observations it suffices for the corresponding projection to be onto on the remaining uniform kernel. A translation in the kernel gives equal sizes for the output fibers.
* Alternatively, to compare the **same symmetric observable**, first randomly permute the words within each weight class using a common permutation for the eight planes. This leaves every plane energy unchanged. It suffices to check the product field law for a uniformly ordered sample without replacement with $r$ positions of weight one and $32-r$ of weight two, for $0\le r\le32$. There are 32 and 96 available positions respectively. Shorter samples follow by marginalization. This argument is an analytic symmetrization and adds no prover randomness.

It is insufficient to show the projection law for each prespecified physical row and then select a residual row by seeing the images. A fiber fixing enough of the reused setup could determine the entire output. The local comparisons for the other 140 images do not imply this extra hypothesis.

On eligible nonzero fibers first replace the expectation of the uncapped polynomial by its expectation under **128** independent field words. Only then exploit nonnegativity to compare the whole polynomial with the full 32-bit digit grid. Injectivity of the eight-digit representation costs at most $(2^{32}/q_f)^{128}\le q_f/(q_f-99\cdot128)$. Applying this factor to individual signed monomials would be invalid. Within the reference grid alone use independence of the digits. Take the worst expectation over each slot's possible placements, and multiply by $251/250$ for L0 and L1 selection. A structurally zero branch costs $w_r p$, covered by the same upper estimate.

Under that additional hypothesis the [integer calculation](mixture.log) yields
$$
 \mathbb E[1_{R_2}J_{32}]\le0.002759411,\qquad
 Z\le0.003905553+0.000036393\mathbb E[1_{R_2}D_*/U]+12.526816 X .
$$
For example $X=0$ and $\mathbb E[1_{R_2}D_*/U]\le2.59$ suffice for the L3 diagnostic. The dependence **between** images can be arbitrary, including exact repetitions. The assumed comparison **within** each image and the source bound are unproved in general.

## Literature search

[Graphify search record](graph.json) gives the frozen snapshot, queries, claim IDs, PDF hashes and evidence links. Three ideas were checked against the cited pages.

* [Fast Bounded-Independence Functions and Their Duals](https://eprint.iacr.org/2026/1182), [indexed page 16](http://192.168.1.112:8765/v1/papers/2026/1182/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=16), distinguishes one uniform linear output from uniformity on a limited family of inputs. This suggested the small projection test. The paper's sampled family is absent from this protocol. The [bounded-independence moment method](https://drops.dagstuhl.de/storage/00lipics/lipics-vol245-approx-random2022/LIPIcs.APPROX-RANDOM.2022.15/LIPIcs.APPROX-RANDOM.2022.15.pdf#page=2) gives further context for the degree argument.
* [Square-Root Log-Rank Standard Deviations for the Higher-Rank Kadison–Singer Problem](https://eprint.iacr.org/2026/2193), [indexed page 195](http://192.168.1.112:8765/v1/papers/2026/2193/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=195), treats an energy and fourth moment together in a matrix comparison. This motivated retaining the joint price. Its theorem is in a different setting.
* [Tight Constants in Talagrand's Boolean Convolution Inequality](https://eprint.iacr.org/2026/2032), [indexed page 39](http://192.168.1.112:8765/v1/papers/2026/2032/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=39), requires independent copies in its antichain bound. The common tape does not provide that premise.
