# How much of a reused setup can a fold reveal?

## Scope

This is a reduction for the [average over honest executions](../refs/akita.txt#L4526). Use the [one-group, one-chunk direct route](../exterior/argument.md#experiment), the [corrected radices](../reference/model.py) and the [specified profile](../refs/schedule-catalog.tsv#L94). Fix the honest root and ordinary query independently of setup and coins. There is no setup offloading. Reserve independent ideal outputs at fresh labels and reuse every setup word at all its occurrences.

Start with one independent proposal per early level and uniform setup. For the image calculations fix the earlier independent coins, including the points and proposals needed to construct a given block. Ignore unneeded stopping constraints. Extend an invalid response at a position by a fixed local default off the passing set. This preserves that position's dependencies. The low-digit calculation uses its own marginal, integrating over its L2 mask draws. We restore first-passing selection and the allowed change to the setup law below. No step treats a revealed full transcript as leaving the setup fresh.

Write $q=2^{32}-99$ and $R_n=\mathbb F_q[X]/(X^n+1)$. For $n=2048,128$, each of the two [CRT factors](../carry/argument.md#local-linear-observations) has degree $n/2$. It reads the paired coefficients as $a\pm i b$, where $i^2=-1$. One factor identifies any polynomial in the short ranges here. If a difference vanishes, $q$ divides $a^2+b^2<q$. Hence every nonzero short polynomial is a unit. See [shortPair](RowSpace.lean).

## One block at a time

Group the common tape into big entries in $R_{2048}$. The first 2,560 are $U$ and $T_0=MU$, where $M$ has 1,024 rows of base-128 root digit polynomials. The first 256 entries also act on each of the 110 rows of $S_1$ to produce $T_1$. The first 640 supply ten disjoint matrix rows for $T_2$. Each uses 64 big entries in order, each cut into 16 small entries of $R_{128}$. For block $b$ of $S_2$ let $s$ be its 1,024 small entries. The ten $T_2[b,a]$ are inner products of $s$ with these ten rows.

The following zero-based geometry follows the [digit and packing maps](../law/prefix.hpp#L10) and [block calculation](../carry/blocks.py). In $S_1$, slots below 16,768 come from the fixed root response and partials. Image $T_0[i]$ supplies eleven slots beginning at $16768+11i$. A nonlinear suffix starts at 28,032 in row 109. For each $b$ let $I_b$ contain just those $i$ whose eleven slots intersect the $S_1$ inputs below.

| Blocks of $S_2$ | Slots used in $S_2$ | Which part of $S_1$ matters |
|---|---|---|
| 0–5 and 10–11 | Response $Z_1$ below 12,288 | Slot $k$ uses position $\lfloor k/48\rfloor$ across the 110 rows, avoiding positions 128 through 194 |
| 12–14 | Partial openings $E_1$ starting at 12,288 | 32 consecutive rows per block, 32 slots per row |
| 16–28 | $T_1$ digits starting at 15,808 | Nine rows $8b-124$ through $8b-116$, with the last half of the first, seven whole rows and the first half of the last |

The [enumeration](layout.py) checks these sets against a second scan of all 1,024 root rows. We omit blocks 6–9, 15 and 29. For blocks 12, 13 and 16–22, $I_b$ is empty. The [earlier proof](../exterior/argument.md#which-images-are-covered) already treats all 90 of their images with a rank exception bounded by $2^{-19450}$ per block.

## Row test

For this block only, observe $z=T_0[I_b]$. Write $L$ for the scalar row space of these linear observations in the dual of the tape. Conditional on $z$, the tape is uniform on an affine fiber. For a fixed linear target its values are uniform on the whole output space precisely when its restriction to the kernel of the observations is onto. If this fails, a nonzero output functional pulls back into the observation space.

Choose the output rows to be certified and their order using the root alone. In the rank test, $Z_a$ is the subspace of tape functionals supported only on the setup entries of row $a$ and the later rows in this order. It is safe to include additional later rows. Restrict such functionals to row $a$, then to one sign $\sigma$ of the **small** CRT decomposition in each of its 1,024 setup entries. Identify the resulting duals with field elements by the trace pairing. Write $p_{a,\sigma}$ for that linear operation and
$$
 h_{a,\sigma}=\dim_{\mathbb F_q} p_{a,\sigma}(L\cap Z_a).
$$

If a joint output functional is nonzero, take its first nonzero row and a nonzero component there. The pullback lies in $Z_a$. Its projection is $\lambda s_\sigma$ with $0\ne\lambda\in\mathbb F_{q^{64}}$. Here $s_\sigma$ is the vector of projected small entries. No other row contributes to this projection. This is the reason to take the first row and restrict before measuring dimension.

* For $Z_1$ and $E_1$ blocks the source is fixed after $z$. Take rows with $h_{a,+}=h_{a,-}=0$. If $s\ne0$, a nonzero entry is a unit and the displayed projection cannot vanish. The selected outputs are therefore jointly uniform on this fiber. For $s=0$ their energies are zero.
* For $T_1$ blocks 23–28 take rows with both dimensions at most 2,048. The next two sections bound the exceptions. Additional rows can use a separate test for unused addresses.

A sufficient support test counts distinct big columns touched by $M[I_b,:]$ in the 64 columns of row $a$. If that count is $c$, each projected dimension is at most $16\cdot64c=1024c$. Thus zero columns suffice in the first case and **two** in the second. The earlier [tail test](../carry/next.md#extension-using-a-local-rank-test-on-the-root) implies dimension zero because it lets a tail shift cancel any prefix shift. Its conclusion about the projection holds even if the prefix support is large.

## When the T1 slices still vary

Fix $z$. The $S_1$ inputs to the nine rows are now fixed. Let $y$ collect their raw $T_1$ slices and $L'$ be the augmented observation space. It is fixed given $z$ before observing $y$. Put $d=\dim L'-\dim L$. Conditional on $z$, $y$ is uniform on an affine space of size $q^d$.

Either $d=0$ or $d\ge1024$. The kernel of the $T_0$ observations is an $R_{2048}$-submodule. Any varying whole $T_1$ output on that kernel has image a nonzero ideal containing at least one CRT factor. Its projection onto either contiguous half of the 2,048 coefficients is onto, since a vector supported in just one factor has halves related by an invertible scalar. Every slice contains at least a half. No independence among the nine slices is required.

For each sign and row the new dimension is at most $h_{a,\sigma}+d$. Intersecting nested spaces with the same $Z_a$ increases dimension by at most the original increment, and mapping both by the same $p_{a,\sigma}$ preserves this inequality. [rowIncrement](RowSpace.lean) proves it. Failure of the rank test on a fiber now places $s_\sigma$ in one of at most $20q^{64}$ spaces of dimension at most $2048+d$, after dividing out the multiplier. These spaces may depend on $z$.

Each physical coordinate of $s$ has a fixed role. A single base-16 digit lies in $[-8,7]$, a sum in $[-16,14]$ and a difference in $[-15,15]$. There are at most 31 values at each site, hence at most $31^2=961$ for one projected pair. A scalar space of dimension $k$ meets this grid in at most $961^k$ points by pivot coordinates. [gridCount and gridFibres](RowSpace.lean) prove the count by slicing. One projection recovers $s$ by shortness, packing is invertible in odd characteristic, and the eight complete digit planes recover $y$.

For positive $d$ the probability of a rank exception at fixed $z$ is therefore at most
$$
 20q^{64}\frac{961^{2048+d}}{q^d}
 \le 20q^{64}(961^3/q)^{1024}.
$$
Using the coarser 33 values at every site would make this estimate exceed one. The [checks](verify.py) verify both conclusions and the two signs on the actual alphabets.

## When the T1 slices are determined

When $d=0$, $L'=L$. For a nonzero source, failure puts $s$ on a list of at most $20q^{64}961^{2048}$ possibilities **independent of the observed value** $z$. The zero source produces zero outputs and needs no rank guarantee. For each nonzero listed source choose a nonzero raw slice. Bound that slice's mass in the original one-proposal law, dropping the condition $d=0$ and the restrictions on the other slices.

For [ordinary T1 rows](../carry/argument.md#from-t0-to-t1-for-every-fixed-root), off an exception of mass below $2^{-5000}$ per row the image is zero or uniform in the local fiber used there. A prescribed nonzero slice therefore costs at most $q^{-1024}$ on good fibers. This includes fixed inputs. In the [single-entry boundary case](../carry/argument.md#a-single-active-boundary-entry) the one active entry consists of eight planes from just 256 raw words. Expose only those words. If the resulting multiplier is nonzero it is a unit. Held fixed, multiplication on the unrestricted tape followed by slicing has rank at least 1,024. Restricting to these 256 observations loses at most 256 dimensions. Thus even here any specified nonzero slice costs at most $q^{-768}$. This last estimate does not rely on 1,024-wise independence.

Union the ordinary exceptions once per row. Charging all nine choices of slice for each list entry gives the bound
$$
 9\cdot20q^{64}961^{2048}q^{-768}+9\cdot 2^{-5000}.
$$
The marginal step would fail for a list chosen from the revealed $z$. Equality of the two row spaces is what removes that dependence.

## Six rows beyond the first 256 entries

For $a=4,\ldots,9$ there is another sufficient test in blocks 23–28. The $T_1$ matrix uses none of those setup entries directly. In a row of 64 big entries, entry $j$ (local offset) aligns with 16 consecutive small source polynomials. These are all eight digit planes of one native group of 256 raw $T_1$ scalars. The nine slices partition the 64 offsets by $\lfloor(j+4)/8\rfloor$, with sizes $4,8,8,8,8,8,8,8,4$. [layout.py](layout.py) checks the alignment against the physical slots for each block.

For each slice require **one** such group where the corresponding big setup column $64a+j$ is zero throughout $M[I_b,:]$. Choose these nine offsets before observing the tape. If $s\ne0$, some raw slice is nonzero. Unless every scalar in its chosen group vanishes, some small source entry there is a unit. Varying its paired small setup entry then changes the target arbitrarily while leaving $z$, all nine raw slices and all other output rows unchanged. The reason is that this address is absent from both the local $T_0$ observations and the first 256 setup entries. [extendRows](RowSpace.lean) proves how such shifts extend a surjective collection to all the additional rows. Apply the rank argument to the first collection alone.

Bound the exceptional event of a nonzero slice with an all-zero chosen group before fixing the observations. For ordinary rows use the same marginal as above. For the single-entry boundary case use the [128-coordinate bound](../carry/argument.md#a-single-active-boundary-entry) on just the first half of the chosen group. Its two exceptional counts sum to less than $2^{-336}$ by the [exact check](verify.py). A zero image cannot supply a nonzero slice. Thus the extra charge is at most
$$
 6\cdot9\left(q^{-128}+2^{-336}+2^{-5000}\right).
$$
This argument allows 55 of 64 columns to be occupied when the remaining nine are suitably placed. Even four occupied columns can invalidate the test if they fill an entire half-slice. Adding the positive-rank, zero-rank and unused-address charges gives a bound **below $2^{-277}$ per block** by [rank_loss](charges.py).

## Examples

The [layout record](layout.txt) identifies 89 root rows that feed blocks 23–28 but none of the selected response or partial blocks. In the first 640 columns allow arbitrary support on these rows at offsets 0 and 1 in each of the first four matrix rows, and at every offset except $3,11,19,27,35,43,51,59,63$ in each of the last six. That permits $4\cdot2+6\cdot55=338$ big columns. Set all other prefix entries to zero. All 1,920 tail columns can be arbitrary. The restriction is on the digit matrix of an admitted root.

For a concrete example take the ordered 89 rows and the first 89 distinct allowed columns in increasing order, putting one unit on each matched pair and setting everything else to zero. In the assigned root block, column $k$ is realized by a constant polynomial $128^{k\bmod5}$ at position $\lfloor k/5\rfloor$. This is an allowed coefficient and yields exactly that base-128 digit. Both CRT components have rank 89 and tail rank zero. Blocks 27 and 28 respectively see 35 and 61 of the unit rows, so even their local tail tests fail. All 240 images in the full plan qualify here.

For the [six-block family](../pivots/README.md), overestimate the support by the full rectangle of rows 800–805 and columns 0–29. Only output row zero in blocks 0, 1, 10, 11, 27 and 28 is omitted from the full plan. This gives 234 covered images and leaves 66 priced directly. These counts describe marginal estimates for each block separately. The earlier question of retaining randomness after all other images have been fixed has a stronger conditioning requirement.

The [history calculation](cases.py) uses that rectangle for the first six examples, direct support for the 56 scattered entries and the [previous tail witnesses](../exterior/argument.md#which-images-are-covered) for the other four. An empty set in the support calculation for these last four records that the tail eliminates all prefix restrictions. It makes no assertion that their actual prefixes vanish.

## Two tests for the same history

Use the [column layout](../columns/argument.md#what-remains-in-a-column). In the mixed plan consider blocks 10–14 and 16–28. In the full plan add blocks 0–5. For each plan choose the eligible image rows by a fixed rule from the root before inspecting outcomes. It is valid to use fewer rows. The replay uses the support and tail tests just described. Every plan retains at least the original nine complete blocks in the replay. For a universal rule always include those nine.

* Replace the eight energies of each eligible image $10b+a$, starting in slot $3312+80b+8a$, by 4,816. Leave every ineligible image unchanged.
* Replace each [supported low response cell](../mixed/argument.md#which-positions-are-covered) by 4,928. Keep all other response energies, including middle and high. Charge the 192 binary cells at 224 each.
* Replace each partial-opening energy by its [input-dependent charge](../excess/argument.md#charges-before-the-point) $c_{bj}$. Use an independent set of columns chosen from $S_2$ alone, charging all leftover nonconstant coordinates at their cap. These charges are the same for both plans.

Let $B'_j$ be the resulting column total and $b_t$ the baseline, 49,000 for type $t=1$ at $j<80$ and 44,500 for type zero elsewhere. Put
$$
 y'_j=(B'_j-b_t)_+,\quad I=\sum_{j<240}(y'_j)^2,\quad O=\sum_{240\le j<512}(y'_j)^2,\quad V=5I+2O.
$$
When the actual partials are restored, call the new excess $y_j$. The [shared-point argument](../excess/argument.md#one-event-for-all-240-cells) bounds their positive contribution by deviations of magnitude at most 9,520, with sum of squares at most 441 million off one event. For $k\ge3/2$, [openingPlan](ChargesBySource.lean) gives
$$
 \sum_j y_j^2\le(1+k)I+O+(1+1/k)441000000
 \le (1+k)V/5+(1+1/k)441000000.
$$
Each integer excess is at most $\max(\lfloor\sqrt{V/5}\rfloor+9520,\lfloor\sqrt{V/2}\rfloor)$.

| Plan | Limit on $V$ | $k$ | Limit on $\sum y_j^2$ | Maximum $y_j$ | Bound on one rejection outside exceptions |
|---|---:|---:|---:|---:|---:|
| Mixed | 1,080,000,000 | 3/2 | 1,275,000,000 | 24,216 | 0.982644 |
| Full | 150,000,000 | 4 | 701,250,000 | 14,997 | 0.993115 |

The [older split](../excess/separation.md) is still valid with the new uncovered set. The mixed cutoff even allows the pair of squared budgets $19000^2,13800^2$ since $(19000+13800)^2=1075840000<1080000000$ by the weighted Euclidean triangle inequality. This sufficient condition has no assumption of independence.

## Charging low and image deviations separately

Write $C(e)$ for the [integer price](../columns/table.txt) of a column of actual energy $e$, with scale $S=512\cdot10^9$ and step 50. The [signed-sum proof](../columns/argument.md#removing-the-support-conditioning) gives the rejection bound $\sum C(e)/S$. Put $m$ equal to the number of image cells in the column for the proposed blocks, before omitting any rows. Pad missing deviations by zero. There are two low slots and $m$ image slots. Their actual deviations from the replacements are $x_i,z_i$. Off the cutoff events they sum to at most $K=2(8800-4928)+2800m$, and $e-b_t\le y_j+\sum x_i+\sum z_i$.

Use a common linear coefficient $a$ but separate quadratic coefficients $b,u$ for low and image deviations. All pairs below are ordered by type zero, then one.

| Plan | $a$ | $b$ | $u$ | $\beta$ | Low allowance divided by $S$ |
|---|---|---|---|---:|---:|
| Mixed | 54,000 and 119,000 | 52 and 85 | 85 and 160 | 105 | 0.240 |
| Full | 64,000 and 119,000 | 56 and 105 | 120 and 205 | 120 | 0.250 |

Write $H_c(d)=c((d+a/(2c))_+^2-(a/(2c))^2)$. The [exact step check](charges.py) selects a fixed charge $g_{tm}$ so that at the first integer $e$ of each price interval through baseline plus peak plus $K$, including zero, there exist $\ell\ge s\ge0$ with
$$
 C(e)\le g_{tm}+\ell(e-b_t)-(\ell-s)K
          -(2/b+m/u)(s-a)^2/4-\ell^2/(4\beta).
$$
This extends through the interval by monotonicity of the right side with the same slopes. Tangents of the two clipped quadratics and completing a square give
$$
 C(e)\le g_{tm}+\beta y_j^2+\sum_i H_b(x_i)+\sum_i H_u(z_i).
$$
See [splitColumn](ChargesBySource.lean). The [certificate](bounds.tsv) records each fixed charge by type and multiplicity and each image allowance by the number of type-one cells in its block.

Apply the [low-plane moment calculation](../columns/argument.md#joint-probability-and-stopping) with these coefficients and allowances. This includes the common cutoff at 8,800. For the image side, conditional on good local observations, either all selected outputs of a block vanish or they are uniform together. Zero outputs have nonpositive penalties. In the uniform case use the [independent digit comparison](../exterior/argument.md#charging-the-unobserved-images) costing at most $q/(q-99\cdot1280)$ once per block. For each tilt the computed upper bounds for both single-cell truncated exponential moments are at least one. One may therefore use the upper product for all 80 cells even when summing only a subset. See [removeFactors](ChargesBySource.lean). This uses the upper bounds themselves, without assuming that truncation increases the true moments.

For each proposed block the cutoff and penalty exceptions under this comparison cost at most
$$
 \frac{q}{q-99\cdot1280}\left(80\Pr_{\rm digits}[X>7616]+2^{-34}\right),
$$
where $X$ is the packed energy of one uniform digit cell. Add the applicable rank exception. The [calculation](charges.py) sums over blocks and both plans, charging the common low cutoff only once. The total uniform one-draw mass $u_0$ is at most $125490\cdot10^{-12}$. This union allows arbitrary dependence between tests, plans, low digits and images. Summing the deterministic charges, the low allowance and the image allowances gives the rejection bounds above.

## Choosing blocks after the history

Fix the eligible outputs of each block as above. For a given plan and any subset $D$ of its proposed blocks, replace the eligible outputs only in blocks belonging to $D$. Use the same column constants, keeping $m$ at the proposed count. Omitted deviations are zero, with $H_u(0)=0$. Their actual energies remain in $B'_j$. The per-column bound and cutoff hold for each such choice on the same good event.

For each proposed block $b$, let $F_b$ be the sum of its eligible image penalties and $J_b$ its certified **nonnegative** allowance. Off the already charged exceptions, $F_b\le J_b$ simultaneously. For every subset,
$
 \sum_{b\in D} F_b \le \sum_{b\in D}J_b\le\sum_b J_b.
$
[selectBlocks](ChargesBySource.lean) proves this even if some penalties are negative. The first inequality uses all the good block events at once. There is no extra union over the possible subsets. This does **not** authorize selecting individual outputs within a block after inspecting them. The bound on the block's sum need not hold for a subset of its summands.

In the final statement take $V_{\rm mixed}$ and $V_{\rm full}$ to be the minima of $V$ over these choices for the respective plans. In particular choosing only blocks 12, 13 and 16–22 gives the [previous score](../excess/argument.md#return-to-the-l3-test) exactly. For **every** fixed admitted root, the joint probability of reaching L3 and exhausting its attempts is therefore at most the probability of reaching L3 with that old score above 1,080 million, plus the same additive amount below. This improves the sufficient cutoff of 980 million. Choosing the empty set is also valid.

The [minimization](choice.py) uses 32 groups of 16 consecutive columns around the 512-column cycle. Block $b$ starts at group $(15+5b)\bmod32$ and spans five groups. Starts are distinct, so the cost at one group uses only the choices at that start and the previous four. Enumerate the 16 initial four-bit states. At each step try both choices at an available start, otherwise zero, and keep the least accumulated cost for each new state. Require the final state to equal the initial state. This enforces wraparound exactly, and each legal subset gives one such closed path. [Checks](verify.py) compare small instances against exhaustive minimization including a case where the only gain crosses column zero. The [saved decisions](choices.tsv) give block numbers for each minimum, with a dash for the empty set. Each result is checked by recomputing the selected columns directly. These decisions belong only to the proof analysis.

## Changing the setup law

Allow $n\le2^{23}$ independent scalar setup words, each within total variation $\delta=q/2^{64}$ of uniform on $\mathbb F_q$. Count each distinct address once. The per-word likelihood ratio $R$ against uniform has mean one, $\mathbb E(R-1)_+\le\delta$ and $0\le R\le1+q\delta<2$. With $h(x)=(x-4)_+$,
$$
 h(xr)\le h(x)+(r-1)_+h(2x)\qquad(x\ge0,\ 0\le r\le2).
$$
Use monotonicity for $r\le1$ and convex interpolation between 1 and 2 otherwise. Write $L_i$ for the product of the first $i$ ratios and $A_j(i)=\mathbb E h(2^j L_i)$. Independence gives
$$
 A_j(i+1)\le A_j(i)+\delta A_{j+1}(i).
$$
Initially $A_0,A_1,A_2$ vanish and $A_3(i)\le8\mathbb E L_i=8$. Pascal's identity gives $A_0(n)\le8\binom n3\delta^3$. For any loss $0\le f\le1$ of uniform mean at most $u_0$,
$$
 \mathbb E[L_n f]\le4u_0+8\binom n3\delta^3 .
$$
[clipStep, freshWord, threeSteps and setupTransfer](Setup.lean) verify these inequalities under their stated hypotheses. The setup experiment gives the product law. Earlier independent coins can be integrated into the loss. In particular this argument applies when the witness later uses the same address many times.

Multiply this bound by the [first-passing density bound](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) of 1.009. The result is at most $516499\cdot10^{-12}$. Add the [shared-point exception](../excess/argument.md#one-event-for-all-240-cells) once, at most $379825\cdot10^{-12}$. That estimate holds for every fixed $S_2$ before the fresh point. It needs no change of setup law. Where either test passes and these exceptions do not occur, use the larger of the two unrounded rejection bounds raised to 4,096, conditional on the history. The only independence used for this power is freshness of the L3 attempts.

For $J$ the event of reaching L3 and $H$ the event of exhausting the coefficient attempts, the resulting [exact rational comparison](charges.py) gives
$$
 \Pr[J\land H]\le
 \Pr[J\land V_{\rm mixed}>1080000000\land V_{\rm full}>150000000]
 +896324\cdot10^{-12}.
$$
The additive amount is rounded upward after summing. No division by $\Pr[J]$ occurs. The proof leaves the probability of both large scores open for arbitrary roots. It also leaves the effect of L3 selection on L4 open.

## Papers and checks

The [IACR Graphify record](graph.json) gives the exact searches, frozen snapshot, paper hashes and evidence pages. These were the useful distinctions.

* [Improved Reductions from Noisy to Bounded and Probing Leakages via Hockey-Stick Divergences, Definition 1](http://192.168.1.112:8765/v1/papers/2024/1009/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=6) suggests charging only the excess likelihood above a threshold. The factor four corresponds to $t=2$. The independent-word recursion above derives the numerical excess for this setup.
* [Improved GGM Witness-Encryption Bypassing Rank Gap, Theorem 6.1](http://192.168.1.112:8765/v1/papers/2026/2995/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=20) treats concentration on a short grid separately from minimum rank. Here the counting argument uses fixed coordinate alphabets and injectivity in one CRT component. It needs none of the witness-encryption assumptions.
* [Optimal Proximity Gaps for Subspace-Design Codes and (Random) Reed-Solomon Codes, Lemma 4.1](http://192.168.1.112:8765/v1/papers/2025/2054/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=20) tracks the dimensions of individual restrictions in a coding problem. Here ordinary linear algebra bounds the increment for each output row. We assume no subspace-design property of the root.
* [Adaptively CCA-Secure Threshold Decryption from Lattices with Polynomial Modulus, p. 19](http://192.168.1.112:8765/v1/papers/2026/1627/pdf?snapshot=48a87efae5e1e8cfb7eb0dc9ef74c38e97abd518bbc26a20898d22c976525b1a#page=19) studies noisy observations. The earlier observations here are exact. Its smoothing hypothesis gives no guarantee for these fibers.

The [replay script](replay.sh) compiles the Lean lemmas with warnings as errors and checks [every reported axiom list](axioms.log). It recomputes [the numerical certificates](bounds.tsv), checks the support examples and [reconstructs the histories](results.tsv) against the earlier hashes and independently checked opening minors. [Additional tests](verify.py) enumerate small linear maps and likelihood products, exercise the boundary between two and three columns, fill each of the nine gaps in turn, and check the scalar prices. The schedule, common-tape interpretation, CRT arguments, probability conditioning, inherited moment bounds and numerical composition are partly mathematical and partly executable checks. Lean does not yet derive the final probability statement from a protocol definition.
