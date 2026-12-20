# L3 under the shared setup with dependent image words

Fix any admitted root and ordinary query before drawing the [ideal shared tape and honest coins](../historymass/README.md#experiment). The target here is the joint probability of reaching L3 and exhausting 4,096 attempts. The [direct fp32 schedule](../refs/schedule-catalog.tsv#L94) still sends 73,231 bytes. The 0.004 target is a diagnostic for this stage.

**The general case remains open.** The [previous comparison](../collective/local.md) needed a test on up to 32 words of one image. The new test needs at most **12**. It can also accommodate exact linear relations among these words. This changes what we need to prove about the 160 unresolved T2 images. Different images can depend arbitrarily on each other.

For every fixed input, let $R_2$ denote reaching L2 and $H_3$ denote L3 exhaustion. With the definitions below, in probability units,
$$
 \Pr[H_3]\le C_{\rm ref}+\Delta_{\rm image}
                  +\mathbb E[1_{R_2}D_{\rm response}].
 \tag{1}
$$
The first row below uses the original image positions. Each other row permits the indicated operations on **each** of the 160 images. The operation combines two word weights in a mathematical average. It never changes a word of the proof. The table gives upper bounds on the reference term. A row suffices if the last two terms of (1) together fit its margin.

| Allowed operations | Reference in parts per billion | Margin to 4,000,000 |
|---|---:|---:|
| None | 3,941,497 | 58,503 |
| At most one merge | 3,953,605 | 46,395 |
| At most two merges | 3,979,991 | 20,009 |
| At most four merges on disjoint pairs | 3,993,351 | 6,649 |
| At most three arbitrary merges | 4,025,367 | −25,367 |

[Exact enumeration](relations.log) includes all zero, one, two and three merge patterns. The last row shows a limitation of this estimate. It supplies no lower bound on failure. The first four rows still require estimates under the honest law. The previous 32-word test gave a lower reference term of 3,905,553 ppb under its stronger comparison hypotheses.

For example, the following two bounds together would resolve this stage for a given request. First, bound the reached probability of **any** failure of the two-merge comparison by $10^{-5}$. Second, show that the [raw column expectation](#one-raw-column-as-an-alternative) is at most $565\cdot10^{-9}$. The cost in ppb is then at most $3979991+10000+565\cdot224896000/12708737<4000000$. Both estimates must hold for each fixed admitted request. Counting archived inputs cannot establish either one.

## Where the two extra costs come from

Use the [same column prices and pooled image allowances](../collective/README.md#charging-the-160-images-together), with $S=512\cdot10^9$, $t=623/625$, $K=tS$, $M=510\cdot10^9$, $\alpha=3/5$, $\beta_0=37/25000$, $\gamma=200/199$, $\beta=\gamma\beta_0$ and $g=K-\alpha M$. The price $C_j$ bounds the contribution of physical column $j$ to a union bound on one L3 attempt. At a reached L3 history, $S q_3\le\sum_j C_j$ for its one-attempt rejection probability $q_3$. Let $W_j$ be the pooled image allowance, $V=\sum_j W_j$ and
$$
 y=\mathbb E[1_{R_3}(q_3^{4096}-t^{4096})_+\mid h_2]
$$
on the actual selected law at a reached history $h_2$. Here $R_3$ denotes reaching L3. The common tape, L2 masks, and opening point retain their original dependencies.

**Response cost.** A bound valid at every such history uses one raw L2 proposal. On a pass put $P=\sum_j(C_j-\alpha W_j)_+$ and on a stop put $P=0$. When $q_3\le t$ the excess vanishes. Otherwise $K\le \sum C_j$ and the excess is at most one. Thus [proposal](General.lean) and the [first-passing comparison](../directl3/argument.md#experiment-and-target) give
$$
 (K-\alpha V)y\le\gamma\mathbb E_{\rm raw} P\le \beta V+u,
 \qquad u=\gamma(\mathbb E_{\rm raw} P-\beta_0 V)_+ .
 \tag{2}
$$
The positive part sits outside the sum and the conditional mean. If the [column moment bounds](../collective/local.md#keep-the-source-correction-separate) apply, $u=\beta D_*$ is another valid offer. Each offer is fixed before the candidate draw. One may use the smaller valid upper bound. No universal moment cap is assumed.

Our price comparison gives $y\le A+7u/g$ with $A$ the sum of the image charges below. We can cap $A$ at one or cap each nonnegative summand at one since $y\le1$. For any [other certified conditional bound](../sharedtail/README.md#the-original-trial) $B$ on $y$ in probability units, and any lower bound $L\le A$ using the same caps and choices, take
$$
 D_{\rm response}=\min\{7u/g,(B-L)_+\}.
$$
Use $B=1$ if needed. [fallback](General.lean) justifies this before averaging. For the moment offer the coefficient per billion units of $D_*$ rounds up to 50,950 ppb. A single-column sufficient condition is given [below](#one-raw-column-as-an-alternative).

**Image cost.** Use the [established 140-image partition](../halfrows/README.md#the-price-of-140-images), its rank allowance and its rules for choosing rows. There are 23 whole groups and eight additional images compared by halves. Order the other 160 positions by band then row within each block. Use the [fixed weights](../collective/mixture.py) for all 191 positions, splitting an extra image's weight equally between its halves. A merge tree for a residual image splits its weight by the probabilities of its leaves. Call the contributions to $A$ from the 160 positions $A_r$, each capped at one after averaging its leaves.

Let $m_r$ be the maximum expected **uncapped** weighted price on the reference digit grid for position $r$ over its allowed bands and leaf patterns, multiplied by $q_f/(q_f-99\cdot128)$ for $q_f=2^{32}-99$. Write $G$ for the previously certified good event for the 140 images. We may use
$$
 \Delta_{\rm image} =
 \sum_r\left(\mathbb E[1_{R_2\cap G} A_r]-\frac{251}{250}m_r\right)_+ .
$$
Every expectation uses the original joint mass, including selection. This definition needs no distribution hypothesis. For example, if a slot can be compared on good fibers, its remaining fee is at most the reached probability of its exceptional fibers. Alternatively charge the union of exceptional events **once** by $y\le1$ and restrict $G$ in the formula to the complement. The base term then includes that union cost separately. Bounds on slot means must cover the actual choice of slot. A marginal law before selecting a row from its outputs would not suffice.

To obtain (1), integrate on $R_2\cap G$, paying $t^{4096}$ once and $2^{-76}$ for the earlier rank exceptions. For each known group drop unrelated stops on its nonnegative charge and use its own comparison. Apply $251/250$ for L0 and L1 and the previous field density with 1,280 words. These terms together cost at most 1,152,504 ppb. Add $(251/250)\sum_r m_r$. This gives the [first reference cost](allowance.log) and the other rows after changing the allowed patterns. [integrate and target](General.lean) check the final addition. The factor $\gamma$ for L2 is already in (2).

## Reducing the degree of the test

Use $p=\beta M/g$, $c=\beta K/(\alpha g)$ and $h=\alpha/g$. For each group $i$ assign a centered image price $z_i$ as below, with $V\le M+\sum_i z_i$, weight $w_i>0$, $\sum_i w_i=1$, and $v_i=h z_i/w_i$. For split positions include the branch probability in **both** $z_i$ and $w_i$. At $x=\sum_i w_i v_i$, equation (2) implies
$$
 (1-x)(y-p)\le c x + u/g.
$$
The proof uses $0\le y\le1$ even where $1-x\le0$. Define
$$
 L(v)=p+c(v+4v^2/3),\quad
 H(v)=\tfrac95[(v+19/200)(v-1/10)(v-43/200)]^2 .
$$
The [Lean proof](General.lean) constructs a common $s\in[43/200,99/100]$ for which
$$
 y\le L(x)+H(s)+H'(s)(x-s)+7u/g .
$$
It takes $s$ equal to $x$ clipped to that interval. Up to $6/7$, `reserve` pays the remainder of the reciprocal. Above it, `upper_line` uses $y\le1$. On the tangent interval $0\le H'(s)\le7$. On the whole real line each tangent there is bounded by $H(v)$ and by $5v^8/2$. Convexity of $L$ and linearity of the tangent give the sum of local charges in `combine` and `trial`. We only need the upper bounds on these tangents. Global convexity of the sextic is unnecessary.

Use the [earlier centered prices](../collective/README.md#integrating-the-comparison) on the known groups with local charge $w_i[L(v_i)+5v_i^8/2]$. For a residual image use the same [quartic majorants](../collective/mixture.py) of the integer cell prices, with their own rounded reference means subtracted. Each digit plane has weighted squared energy $e$, and $X=(e-4816)/400$. Write $a(X)$ for the polynomial with the listed integer coefficients, subtracting 1,000 times the rounded mean from its constant term. In this paragraph $d,e_4$ are its cubic and quartic coefficients. Put
$$
 b(X)=a(X)-(X-1)^2(X-5)(d+(X+7)e_4).
$$
This leaves a quadratic. With $J$ the degree-six polynomial with coefficients in ascending order $(-1330,-1007,4092,816,-1418,-98,100)$, [allowance.py](allowance.py) finds the smallest nonnegative $k$ with $a(X)\le b(X)+kJ(X)^2$ on the integer energy grid. [Independent comparisons](controls.py) check all 57,348 cases. Energy 6,980 attains equality in every band and rules out reducing $k$.

Write $\lambda=h/(1000 w)$ for the original position weight $w$, using the unsplit weight. Across its eight planes let $v=\lambda\sum a(X)$, $v'=\lambda\sum b(X)$ and $e'=\lambda k\sum J(X)^2$. Then $v\le v'+e'$. By `sum_correction` the following local price suffices, multiplied by the branch weight,
$$
 f=L(v)+H(v')+7e'.
$$
Its three terms have degrees at most 8, 12 and 12 in additive plane energies. [image](General.lean) checks that the expansion is a sum of functions each reading at most twelve scalar words. Each word supplies its eight digits together. On a structurally zero image set the deviation to zero and use $L(0)+H(0)$, covered by the reference mean. On known zero groups use $L(0)$.

## What to prove about the setup

On the one-proposal experiment use a local exposure that fixes the placement, the source and any tests used to select this slot. Unrelated restrictions may be dropped separately on nonnegative costs. A sufficient condition on each live fiber is that every projection of the output onto at most twelve words is uniform. [Test.expectation](../collective/Local.lean) transfers the full polynomial mean to 128 independent uniform field words. Only then use nonnegativity and injectivity of the field encoding to compare with the full independent digit grid. The density multiplier cannot be applied separately to signed monomials. No comparison between slots is needed.

### Exact linear dependencies

Suppose the varying parts of the 128 words are linear forms on a uniform affine setup fiber. Let $D$ be the span of all nonzero relations supported on at most twelve positions. Allow arbitrary longer relations. Assume no individual form vanishes. A position fixed at the field word zero can first be replaced by a separate uniform reference word, since this can only raise the energy and the original integer prices are increasing. Use that device before applying the quartic majorant. A fixed nonzero word needs separate accounting.

If there is a short relation, choose two positions in it, with weights $a,b$ initially drawn from the 32 ones and 96 twos. Replace their combined contribution by weight $a+b$ on the first word with probability $a/(a+b)$ and on the second otherwise. Delete the other word. Use the same choice across the eight planes. At fixed word values the preceding energy is the weighted average of the two new energies. The quartic is convex since $e_4>0$ and $3d^2\le8a_2e_4$ with $a_2$ its quadratic coefficient. Hence its original price is bounded by the average of the two new prices. This comparison holds before applying the common tangent, with both leaves included in the sum giving $V\le M+\sum_i z_i$.

Every deletion strictly lowers the dimension of $D$. The new short relations extend by zero in the deleted position, and the chosen relation has a nonzero entry there. [drop_rank, split_relations, merge and split_cost](Relations.lean) verify these steps. The tree depends only on the linear forms. When no short relation remains, all projections of size at most twelve are onto. Use the reference comparison on the surviving positions with their new weights. The number of merges is at most $\dim D$. In particular, rank at least 126 with no fixed words suffices for the two-merge row. The row also covers lower total rank when only two dimensions of relations have short support. The four-pair row requires a tree in which each path combines at most four disjoint pairs.

[relations.py](relations.py) convolves centered digit moments for every resulting weight multiset. We keep the original constant allowance, means and analysis weights. Recomputing the leaf moments about the original mean charges the increased variance. The argument allows different relations and different placements for every image.

### Approximate cancellation and repeated images

On an unsplit position use the [digit spectrum bound](../excess/argument.md#the-digit-spectrum). The normalized Fourier norm of each $X$ is at most $224\cdot1200/400=672$. The triangle inequality and convolution applied to $f$ give $\|\widehat f\|_1<2^{94}$ for every band and placement, checked in [allowance.py](allowance.py). Every frequency in this expansion uses at most twelve words. For example, if all nonconstant frequencies on these supports have bias at most $2^{-124}$ on their own comparison fibers, the **total** extra fee after selection is below one ppb. This follows by summing the weighted errors with total residual weight at most one. It is a sufficient bias target, still open for arbitrary roots.

For the ten outputs of block 14 satisfying the [earlier separation condition](../repeat14/README.md#which-inputs-qualify), the prior character calculation now pays for their contribution to the actual L3 comparison. For each such image the difference in the mean of its capped charge from the uncapped reference charge is bounded above at fixed background and point by
$$
 \min(1,2^{94+128}S_0^4)\le2^{56}S_0 .
$$
Here $S_0$ is the sum of the eight collision probabilities from [the two directions of setup reuse](../repeat14/README.md#the-term-going-back-into-the-same-tape). The comparison uses the uncapped polynomial for the Fourier bound and the cap only on the actual charge. The image assignment for this block is fixed and the polynomial can be used even on a zero output. Use it on the whole comparison branch, including a possible zero source, when applying the bias estimate. An identically zero source can instead be charged directly. Do not condition on whether the realized output is zero. Since $\mathbb E S_0\le8\varepsilon$ in that argument, the extra charge over ten positions is at most
$$
 10\cdot(251/250)\cdot 2^{56}\cdot 8
 \left(8(29\cdot256/q_f)^7+23/q_f^4\right)<10^{-15}.
$$
The older high-score event alone could not supply this comparison. Arbitrary polynomial mixing can invalidate the required separation. The general estimate (1) retains the actual cost in that case.

## One raw column as an alternative

Let $J$ be an independent uniform physical column used only for averaging. Take one raw proposal per fold through L2 on the same setup, retaining earlier passes and charging zero across a stop. Define
$$
 D_{\rm init}=\mathbb E_{\rm raw,J}
 1_{R_3}\big(C_J-(\alpha+\beta_0)W_J\big)_+/10^9 .
$$
Move the positive part of the conditional mean in (2) inside the raw expectation. The raw passing submeasure has mass at most one. Subtracting $\beta_0 V$ inside the passing integral can only increase this upper bound. Now move the positive part inside the sum over columns and use $W_j\ge0$. [raw_debit and pooled](General.lean) give the finite inequalities. With early selection restored,
$$
 \mathbb E[1_{R_2}D_{\rm response}]
 \le\frac{7\cdot(251/250)\cdot\gamma S}{g}D_{\rm init}
 =\frac{224896000}{12708737}D_{\rm init}.
$$
With zero image excess on the first row, 3,305 ppb for this raw expectation suffices. Its allowance tracks the actual images. The [earlier fixed allowances](../directl3/marginal.md) define a different statistic and have a different target. The conditional formulation (2) retains more cancellation and the option to use the trial.

## What the archived histories show

[residual.py](residual.py) uses the unmerged comparison. On each of the 70 [archived inputs](../collective/pack.py) it computes a lower bound on the actual allowance $A$ over **all** assignments with the required counts by block. On a whole group the calculation uses its centered price. On a half group, Jensen gives a lower bound from the price of the whole cell minus one per cell for rounding. Below the minimum of the base parabola use its value at $-3/8$ and discard the eighth power on the negative side. On a residual position evaluate $f$ directly. Always allow the inactive alternative on all-zero readings. Use the smaller charge when both are possible. Round the terms down at scale $10^{16}$ and the final lower bound down in ppb.

With the [previous conditional bounds](../sharedtail/trial_score.log), the resulting upper bound on the unpaid response cost is zero on 66 entries. One more is within 58,503 ppb. Three larger bounds remain, at 71,116, 70,824 and 184,547 ppb for `classzero0_s1`, `classzero0_s2` and `classzero2_s0` respectively. All three pass the earlier direct conditional test. The shortfall concerns this way of averaging costs. The [replay](residual.log) includes duplicates and synthetic inputs. It gives no frequency under the setup law and cannot be used to estimate the last two terms in (1).

## Verification and evidence

Run `PYTHON=/path/to/python-with-numpy bash research/akita-completeness/general/check.sh` from the checkout with its Mathlib packages and Lean 4.36.0. The [audit](axioms.log) covers 27 new lemmas and two reused ones. Lean checks the finite inequalities, locality of the polynomial, decrease of the relation dimension and convex comparison. The arithmetic uses exact fractions. The [controls](controls.log) independently check the digit moments on all twelve shapes through two merges, the correction on all four grids and the two branches on affine triples. The packing, selection, mapping to affine fibers and Fourier estimates still use written arguments. The numerical replays inherit the earlier source estimates. There is no complete Lean proof from the honest sampler.

Nine Graphify queries were run against the 12,001-paper IACR index. The [record](graph.json) identifies the six checked PDF pages and their hashes. The useful ideas concerned which moments to compare.

* [PikkuFold](https://eprint.iacr.org/2026/1809), [page 28](http://192.168.1.112:8765/v1/papers/2026/1809/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=28), propagates moment comparisons through independent summands. This suggested computing the digit moments only on the comparison grid. Its independence assumption is unavailable across the actual images.
* [A Note on the Pseudorandomness of Low-Degree Polynomials over the Integers](https://eprint.iacr.org/2021/1415), [page 18](http://192.168.1.112:8765/v1/papers/2021/1415/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=18), separates polynomial terms by the coordinates they use. Here we retain odd moments and use the twelve-word projection test.
* [LEASH](https://eprint.iacr.org/2026/2898), [page 5](http://192.168.1.112:8765/v1/papers/2026/2898/pdf?snapshot=dae075a2b79fc4469059dcc8b3d5489930697f5cc74a4dc5f62f8711d56c66e6#page=5), gives deterministic accounting for a different folding construction. It offers no distribution law for the shared tape here.
