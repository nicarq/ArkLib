# Twelve-word tests when the same setup occurs in two folds

For each fixed admitted root and ordinary query, consider the [ideal shared setup](../historymass/README.md#experiment) and the unchanged [73,231-byte schedule](../refs/schedule-catalog.tsv#L94). This result concerns the **36 residual positions in blocks 23–28** of the [L3 comparison](../general/README.md). The other 124 residual positions and the L2 response cost still need their own bounds.

## What follows

Test each of the six windows separately, using only its earlier observations and the fixed request and early coins. The [tests below](#tests-before-observing-the-target) decide whether each residual position has a comparison. Let $E$ mean that at least one of these 36 positions has no comparison. Let $G$ be the earlier good event in the [140-image partition](../halfrows/README.md#the-price-of-140-images), including the local T1 rank and activation conditions.

* On $G$, the joint probability of reaching L2 and a comparison **being declared available but failing** is below $2^{-3600}$. A zero source uses the earlier zero allowance. For a live comparison each projection onto up to 12 words is within $2^{-65}$ in total variation of uniform on its own raw comparison fiber.
* **Every root with no low entries in the relevant T0 rows has $E$ empty.** Arbitrary ranks, repetitions, and even full revelation of a high setup band by the earlier images are allowed. A weaker linear condition suffices below. For this class the remaining positions needing estimates fall from 160 to 124.
* For arbitrary roots the cost of $E$ is open. The case of zero rank after the first observation is covered. After additionally revealing the target setup entries, a loss of all remaining rank cannot be the obstruction in a high band or a full active slice, outside the counted exceptions. Some intermediate ranks and some deficient low slices remain.

In probability units the [no-merge estimate](../general/README.md#where-the-two-extra-costs-come-from) becomes
$$
 \Pr[H_3]\le 0.003941497 + 2^{-161}
  +\Pr[R_2\cap G\cap E]+\Delta_{124}+\mathbb E[1_{R_2}D_{\rm response}].
$$
Here $\Delta_{124}$ uses the previous excesses for the other positions. The bound on new comparison errors includes the cost of the approximation in the polynomial mean. **This does not establish the 0.004 target.** The probability of $E$ concerns the actual selected histories. The comparison fiber law is taken before first-success selection and before conditioning on $G$. There is no independence claim across positions.

## Tests before observing the target

Use the [T1 window layout](../frequency/argument.md#setting). Work first with one proposal at L0 and L1, fixing setup-independent earlier coins including a passing L0 proposal. Write $F=\mathbb F_q$, $q=2^{32}-99$, and $R_m=F[X]/(X^m+1)$. A big entry is in $R_{2048}$, with two component fields of size $Q=q^{1024}$. All whole-product ranks below add the dimensions in these two fields. A scalar rank counts $F$-coordinates. Use the same dual convention as the [earlier rank test](../frequency/argument.md#observations-and-ranks).

Fix one block $b$ from 23 through 28. Observe only $z=T_0[I_b]=M[I_b]U$, of whole rank $r\le422$ and dual span $L$. The first 256 big entries of the uniform tape $U$ form $X$. The nine earlier products are $B(z)X$ over $R_{2048}$. Their rows are 256 entries of the [base-eight decomposition](../reference/profiles.cpp#L67) starting at row $8b-124$. These windows start at or after the root partial openings and end before the nonlinear suffix. Let $J$ be the nonzero rows of $B(z)$ and $n=|J|$.

Retain the last half of the first product, the seven interior products and the first half of the last. Call the 16,384 scalar words $Y$. Let $h$ be the number of retained halves in $J$, counting an interior product twice. Given $z$ the whole rank increment is $t$ and the scalar rank of $Y$ is $D$. Put $d=\lfloor D/1024\rfloor$. The [slice inequalities](../frequency/argument.md#observations-and-ranks) give $t\le2d$, $d\le h$ and $t\le d+2$.

Output $a$ uses big tape entries $64a$ through $64a+63$. Each retained half contributes 64 small polynomials, hence four big setup entries. Let $K$ be the $4h$ entries for $J$ and $Z_K$ the dual supported there. The output is $\langle U_K,s(Y)\rangle$ in $R_{128}$ after splitting the entries, using [eight base-16 digits and linear packing](../law/prefix.hpp#L10). Omitted positions multiply zero. All these choices, including the [choice of the four earlier joint rows](../halfrows/pairs.md#choosing-the-rows), are fixed by $z$ and the earlier coins.

Write $P$ for the dual span after adding all nine whole products to $L$. Let $w=\dim(P\cap Z_K)$. Compute $t'$ as the whole rank of those products on the kernel of $(z,U_K)$, without looking at $U_K$. Use any applicable test below, breaking ties deterministically.

| Test | Sufficient condition | Proof |
|---|---|---|
| Zero increment | $d=0$, including the all-zero window | [Fixed list](zero.md#no-rank-left-after-z) |
| Forward | $d>0$ and $w<8d$ | [Sparse functional list](#the-forward-test) |
| Complete rank loss | $d>0$, $w\ge8d$, $t'=0$ and either $a\ge4$ or $d=h$ | [This branch itself has negligible mass](zero.md#no-rank-left-after-revealing-the-target-entries) |
| Same image | Given $z,U_K$, the scalar direction of $Y$ has the full dimension obtained by letting $X$ vary freely in $B(z)X$ | [Short columns](moment.md#short-columns) |
| Large affine image | $t'\ge15$ | [Counting affine spaces](moment.md#affine-images) |
| One free component | On the kernel of $(z,U_K)$ one component of one whole product can vary freely with the other eight products fixed | [One-product test](moment.md#smaller-parts-of-the-window) |
| Smaller affine image | Some subset of products passes the [explicit chart inequality](moment.md#smaller-parts-of-the-window) after fixing the others | [Same moment estimate](moment.md#affine-images) |

The same-image condition is a dimension comparison between nested affine and linear images. Equality makes the affine image the entire linear image for every feasible $U_K$. The zero linear image is paid as zero. The remaining choices use ranks of linear maps with $B$ fixed. These decisions never inspect the output values to choose a favorable test.

### A class with all 36 comparisons

Let $X^*$ denote the dual supported on the low 256 entries. It suffices that for each block and each **high** band $a=4,\ldots,9$, with $Z_a$ supported on its entire 64 entries,
$$
 (L+Z_a)\cap X^*=\{0\}.
$$
For high targets this leaves $X$ uniform given $z,U_K$, so the same-image test always applies. For low targets $L\cap X^*=0$ already gives $w\le t\le2d$. Use the forward test when $d>0$. Otherwise the full image on free $X$ has dimension zero.

For example take $T_0[j]=U_{256+j}$ for $0\le j<64$, with other rows zero. Each requested digit equals one in its designated position and zero elsewhere, realized by a coefficient $128^{(256+j)\bmod5}$ in the corresponding root word. [The layout check](controls.log) places all 64 rows in block 23's observations. Band 4 is then completely known, $w=8h\ge8d$, so the forward test alone gives no saving for a nonzero slice. The same-image comparison applies at every rank. This example only illustrates the observation geometry. It makes no estimate of the frequency of any particular request.

## The forward test

Given $z,Y$, a failure of uniformity on at most twelve words implies a nonzero output functional supported there whose pullback lies in $P\cap Z_K$. Whole products enlarge the span of actual observations, which is safe for this implication. The space is shift stable since $K$ consists of whole big entries. For a fixed functional the [two-factor and single-factor list counts](../frequency/argument.md#how-many-patterns-can-cause-a-loss-of-output-rank) give at most $16^{1024w}$ possible packed sources, including their known zeros outside $K$. The single-factor case needs the shift by 64. Each source recovers $Y$. There are fewer than $2^{450}$ such functionals, counting all supports together. Thus the conditional probability of failure at a fixed $z$ passing the rank test is bounded by
$$
 2^{450}16^{1024(8d-1)}q^{-1024d}<2^{-3645}.
$$
A zero output from an identically zero source may always take the fixed zero allowance.

## Combining the probabilities

The [moment argument](moment.md) bounds each nonconstant Fourier coefficient on the reverse comparisons by $2^{-256}$ outside a common exceptional event. On at most 12 scalar words Parseval and Cauchy–Schwarz bound total variation by $\tfrac12 q^6 2^{-256}<2^{-65}$. The [polynomial Fourier norm](../general/README.md#approximate-cancellation-and-repeated-images) is less than $2^{94}$, so the mean error is at most $2^{-162}$ times the position weight. Use the full polynomial including at accidental zero values on these fibers. On a structurally zero window the earlier constant offer suffices.

On a missing comparison or a counted exception, charge at most one for the entire history. Else apply the earlier pointwise majorant to the same weighted positions. For each position separately drop unrelated stops and restrictions on the nonnegative majorant. Keep the placement and test choice at $z$. In the forward case keep the test on the fiber at $z,Y$. For the reverse bounds keep the good target-tape condition, which can be checked at $z,U_K$. The label union covers all possible remaining affine offsets. Do not condition the tape on a particular selected label when estimating the exceptional mass. The failed complete-rank-loss branches are charged in full.

The [exact budgets](bounds.log) sum over 60 target choices, both directions of comparison, the earlier [zero-rank list](zero.md), and all discrete shapes in the reverse union. Joint mass on $G$ uses the existing local rank exclusions. The $251/250$ comparison for L0 and L1 applies to each nonnegative cost. The total weight is at most one. This proves the displayed bound with the original reference charge and no change to the retry schedule.

## Verification

Run `bash reverse/check.sh` from the research directory. [Reverse.lean](Reverse.lean) proves the finite even-moment, collision-grid, adaptive tail and rank inequalities under their stated hypotheses. [Audit.lean](Audit.lean) prints their [axioms](axioms.log). [bounds.py](bounds.py) uses exact integers and rational arithmetic. [controls.py](controls.py) independently convolves the digit law, scans the slot layout, and checks finite examples. The correspondence with the protocol, the linear-algebra counts, the character cancellation and the final probability argument include written mathematics. They are not fully formalized in Lean.

[Source review](sources.md) records the five repository revisions and the Graphify pages used for this argument.
