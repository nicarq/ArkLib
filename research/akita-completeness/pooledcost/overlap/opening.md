# Retain a low-rank evaluation and remove the one-variable roots

Use the [block 15 comparison](../openings/opening.md) for one fixed target at a time, fixing the setup-independent passing L0 coins as there and keeping the twelve point coordinates fresh. Assume the two global rank deficits sum to $\Delta\le10$. For each nonconstant character the absolute bias on the comparison law is below $2^{-107}$. The raw substitution loss per image is below $2^{-40}$. At $\Delta\le11$ the same bias holds with substitution loss below $2^{-24}$. These are separate allowances on the original measure. The argument does not filter any points in the prover.

Use $q=2^{32}-99$ and $Q=q^4$. [guarded.py](guarded.py) verifies the rational inequalities below, including all 36 deficit and common-omission choices through ten and all 42 through eleven.

## Which evaluation to keep

Take the two bases maximizing common omissions as in [the paired-word proof](../deficit/pairs.md). For k common omissions there are $S=\Delta-2k$ single omissions. In the [space of variations for block 15](../openings/projection.md) protect the first 32 and the 64 target addresses and omit eleven addresses per common omission as in [the block 29 comparison](../coverage/last.md#substituting-b0-for-the-larger-deficits). Pad the excluded addresses to give the following counts:
$$
 n=1408-96-11k,\qquad s=2n-(2048-\Delta)-10,\qquad D=2558.
$$
Preserving all $T_0$ and the first five whole $T_1$ costs at most $2048-\Delta$ and 10 field dimensions summed over the two large factors. The initial space may be taken with tail zero. Preserving A0 and D0 costs at most D base dimensions. In the remaining space two distinct maps $P_\theta$ of [the evaluation proof](../openings/projection.md#the-linear-space-before-the-ordinary-measurements) have joint scalar rank at least $8s-D$. The evaluations include zero and infinity.

For loss target $f=40$ through ten, or 24 through eleven, put
$$
 t=\lfloor(8s-D)/2\rfloor,\qquad T=\lceil(225+f+85.4S)/2\rceil\le t.
$$
At most one evaluation has rank below t. If one has rank below T, preserve its entire map, at cost at most $T-1$ extra scalar equations. Retain the corresponding functional in each B0 band and substitute the remaining 510 coordinates in that band. Otherwise substitute all 511. The choice is fixed before U. In the first case each remaining nonzero rank-one band has an evaluation distinct from the retained one. Its restricted rank is at least $8s-D-T+1$. [GuardPoint.exceptional](../pool/modules/GuardPoint.lean) checks the two-rank implication. Each retained evaluation is determined by the protected map and $T_0$ through the ordinary product identity.

## Substitution cost

Set $P=(63/100)2^{22}$ and $A=P^{4S}$. Use [the actual paired-word count](../coverage/last.md#substituting-b0-for-the-larger-deficits) on exactly the permitted addresses just selected. For maximum Hankel rank h and formal pullback rank R the raw loss for a tuple is at most $2\cdot4^{-R}A^h$. It uses an ordered basis of offsets in each singly omitted label, with the original conditional paired law after the independent labels. Common omissions use no permitted addresses. The estimate remains valid under the extra fixed linear restrictions, using their reduced R.

When there is no retained evaluation, the rank-one tuples with a common evaluation cost at most
$$
 2\frac{q^8-1}{q-1}A(4^{-T}+(q+1)4^{-t}).
$$
Indeed take projective band scalars for each evaluation, using T for the possible exception. For rank-one tuples using two different evaluations, and also for every rank-one tuple in the case with a retained evaluation, add at most $4q^{16}4^{D+T-1-8s}A$. The two-map rank argument applies to distinct bands because their formal inputs are separate. For $h\ge2$ the formal rank is at least $4hs-D-T+1$. With $v=q^{16}4^{-4s}A<1$ the [Hankel count](../strips/repair.md#counting-actual-digit-solutions) adds
$$
 4\cdot4^{D+T-1}v^2/(1-v).
$$
The sum is below $2^{-f}$. On success the substituted functions are independent uniform conditional on the preserved information by translation. Charge failure on the clipped original term, then remove that restriction on the new nonnegative test.

## Erasures on the opening bundles

Use the [same 192 candidate bundles in twelve rows](../openings/opening.md#the-list-of-observations). The projected native deficiency is at most $1024\Delta$ before the scalar observations, including after freezing other words. Add this amount to the earlier codimensions. For cap ten the three [pivot quotas](../openings/pivots.md) are 238 with no retained evaluation, 254 with zero or infinity and 371 with a finite nonzero evaluation. For cap eleven they are 248, 265 and 382. Indeed, putting $c=11774+1024\Delta$, the required products are respectively
$$
 192k>2(c+764),\quad 180k>2(c+8+764),\quad
 192k>2(c+11264)+3\cdot1529.
$$
In the last case retain the complete $P_\theta$, make the band selection before guessing and then use the two chains on each hypothetical answer. All choices precede the independent point. Keep the zero-frequency bound $480q^{-16}$ from [the original computation](../openings/opening.md#zero-frequency-in-both-equalities), which averages on the same unconditional setup.

## A point loss shared by all the frequencies

For each of the eight types in [the opening sum](../openings/sums.md) the table entries of the multilinear polynomial belong to
$$
 \mathcal A=\{u-8^8 v:u,v\in\{-1,0,1\}\}\subset\mathbb F_q .
$$
The seven ordinary types use a subset of this alphabet. In the last type the two neighboring indices give the displayed difference, an injective transformation of the whole index list. Exclude from the integral any point having any of its twelve coordinates among
$$
 \mathcal R=\{a/(a-b):a,b\in\mathcal A,\ a\ne b\}.
$$
There are 27 roots, so the mass excluded is at most $\eta=12\cdot27/Q$. If a nonzero polynomial has a nonconstant factor in just one variable, specialize all other variables at a Boolean assignment giving a nonzero affine slice. Such a slice exists by multilinear interpolation. The root of this factor is the root of that slice, in $\mathcal R$ by [GuardPoint.root](../pool/modules/GuardPoint.lean). The same exceptional set works for all bundles, types and erasures.

Expand the sum $\gamma$ for a single difference type as in [the point calculation](../openings/sums.md#averaging-over-the-point). For the unnormalized good-point integral this gives
$$
 Q\Pr[\text{good point and zero polynomial value}]-\Pr[\text{good point}].
$$
The probability also averages the independent Fourier indices. On good points remove all the one-variable factors of a nonzero polynomial. With at most one irreducible factor left, the zero contribution before subtracting the good mass is at most $1+110/Q$ by [the multilinear zero count](../../columnlaw/eqweights/eqweights.md#4-zeros-of-multilinear-polynomials). A remaining constant gives zero. If two or more factors remain, their variables are disjoint and the original table has rank one across a split with at least two variables on each side. Use the bound 12 by total degree. Thus
$$
 \mathbb E[1_{\rm good}\gamma]\le110/Q+\eta+(Q-1)\Pr[\nu=0]+12\Pr[\mathrm{split}_{\ge2}].
$$
[GuardPoint.mean](../pool/modules/GuardPoint.lean) checks the weighted sum under these pointwise bounds. In particular the subtraction of the good mass incurs the extra $\eta$ in each type.


On the unerased table use [the same independent maximum atoms](../openings/sums.md#ten-factors-per-word). For a split of sizes $h=2^j,w=2^{12-j}$ with $2\le j\le6$ apply the better of two upper bounds.

* A nonzero column fixes a spanning direction from at most $9^h$ possibilities. Each direction gives a subspace of dimension at most w by injectivity. Remove w largest bit costs and charge the rest.
* Choose a nonzero pivot entry in at most 4096 ways. Expose every index used in its row or column. This uses at most $h+w-1$ indices for an ordinary type and twice that for the last type. Rank one determines all remaining entries by multiplication and division by the pivot. Injectivity determines every unexposed index. Remove the corresponding number of largest costs and charge all others.

Multiply each split bound by $\binom{12}j$ and sum. For the zero table charge all indices. Multiply these two probability terms by $2^{\lceil167k/1000\rceil}$ to condition on zeros at the erasures, as in the original sum. The bound on the mean of the sum G of all the types on good points is below $2^{-108}$ through cap eleven. On the original integral discard the bad points at cost $\eta$, then discard $G>1$ on the good points at the displayed mean cost, on the true guess. During expansion retain both indicators for the corresponding guess. At zero guess frequency the nonzero opening frequencies then cost at most twice that mean since $\exp(G)-1\le2G$ there.

## Nonzero guess frequency

Use [the same nonzero-band argument](../openings/opening.md#nonzero-frequencies-of-the-guessed-evaluations) with the [ten separate factors](../openings/sums.md#ten-factors-per-word). For $a_j=7c_j/54$ at layer j put
$$
 B_j=\sum_{l=0}^{16}\binom{16}l(-a_j/4)^l\binom{2l}l .
$$
This is the grid mean of $(1-a_j\sin^2)^{16}$ by Fourier expansion with $16<q$. Restore the erased factors at cost at most $\prod_j(1-a_j)^{-k}$. Drop both indicators on this nonnegative bound. On the original uniform U the ten successive differences of the $P_\theta$ entries are independent for each of at least 185 complete groups in the chosen bundle. Across the sixteen offsets within one difference the scalings are nonzero. Hölder therefore gives the bound
$$
 3\cdot192 q^3 Q^8\left(\prod_j B_j\right)^{185}\prod_j(1-a_j)^{-k}.
$$
As before, the factor 3 covers all other opening sums on the good set. Summing over bundle choices permits the choice to depend on earlier answers, and the guessed values have their original normalized weights. The expression is below $2^{-227}$ for cap ten and $2^{-206}$ for cap eleven. [The calculation](guarded.log) rounds both products upward on a grid of denominator $2^{64}$ before powering and checks the total bias including all point losses.

For the other blocks use [the shifted substitution](../shifted/rotation.md) for 6 and 7–9 and [the paired count](../coverage/last.md) for 29. The raw B0 losses are below $2^{-160}$ each through eleven. The same [block 14 proof](../openings/opening.md) gives exponent 96, and the [block 29 table through twelve](../coverage/last.md#smaller-exclusions-through-nineteen-missing-ranks) gives exponent 95 with its separate point, mask and boundary exclusions.
