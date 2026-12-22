# Counting the joint image of the eight ordinary products

The [previous block 15 comparison](../overlap/opening.md) kept one evaluation when necessary. We count only the functionals that remain distinct after fixing that evaluation. The new substitution loss is less than $2^{-40}$ per target through $\Delta=20$. With the [opening estimate](../openings/opening.md) the absolute comparison bias is below $2^{-107}$ through $\Delta=15$. The latter exponent concerns a single nonconstant character of a single image on the substituted law. The substitution loss is separate.

## The preserved data

Fix the admitted root and ordinary query, setup-independent data and passing L0 proposal before the uniform tape U, with the twelve fresh point coordinates left to draw. Put $q=2^{32}-99$. Use the [two bases](../deficit/pairs.md) maximizing common omissions. For k labels omitted in both bases there are $S=\Delta-2k$ labels in only one basis. Write
$$
 s=566+\Delta-22k,\qquad d=2558,\qquad
 A=((63/100)2^{22})^{4S}.
$$
Keep the first 32 addresses and the 64 target addresses fixed, and remove the eleven addresses of each residue with a common omission. The remaining early addresses number at least $1408-96-11k$. Take tail variations zero. Preserving all $T_0$ and the first five whole $T_1$ products costs at most $2048-\Delta+10$ dimensions over the two large factors together. This leaves at least s. Imposing A0 and D0 on this space costs at most d base field coordinates. Denote the remaining space of variations by K.

Use the [chunk evaluations](../openings/projection.md) $P_\theta$ including zero and infinity. Two distinct evaluations on K have joint rank at least $8s-d$. Set
$$
 t=\lfloor(8s-d)/2\rfloor,\qquad T=\lceil(266+85.4S)/2\rceil.
$$
Here $T\le t$. At most one evaluation has rank below t. If some evaluation has rank below T, retain that evaluation in all eight products and restrict variations to $K'=K\cap\ker P_\theta$. Otherwise use $K'=K$. The choice precedes the tape. In the retained case use a fixed complementary dual space to the evaluation functional $\ell_\theta$ for the remaining 510 coordinates in each band. The retained value is determined by $T_0$ and $P_\theta$ by ordinary evaluation, including at infinity. These steps have the hypotheses of [GuardPoint.exceptional](../pool/modules/GuardPoint.lean).

## The rank to charge

For a nonzero tuple of functionals on the coordinates to be substituted, form its eight Hankel matrices of size 256 as in [the scalar rank count](../strips/repair.md#dimensions-available-for-b0). Let W be the sum of their images, adjoining the line of $p_\theta$ if retained. Put $r=\dim W$, and let h be the maximum individual rank.

The formal rank R in the digit variables of the tuple's pullback on $K'$ is at least $4rs-d$ without retention and $4rs-d-T+1$ with retention. Indeed the formal digit terms from all eight bands on every allowed chunk vary independently. For the retained case first augment these terms by all scalar linear combinations of the readings of $P_\theta$. Now the formal columns on every chunk span W. The two combinations of chunks four places apart are invertible over the base field, giving four copies of W on each large factor. Restricting to independent free addresses on each sign proves the lower bound $4rs$ before the d scalar measurements. On K the augmented image already contains the annihilator of $K'$, whose dimension is below T. On $K'$ the additional columns vanish, leaving precisely the desired original span.

For any fixed tuple, let u be the rank supplied by the singly omitted labels. Project away their entire image. [The ordered pivot count](../strips/repair.md#counting-actual-digit-solutions) bounds the probability of the remaining equations on the good labels by $2\cdot4^{-(R-u)}$. Common omissions contribute nothing on the allowed addresses. Given the good labels the single omissions have the [independent paired law](../deficit/pairs.md). If l offsets per band suffice to span that band's Hankel columns on the restricted variations, use those offsets in all layers and all eight groups of that band's singly omitted labels. Freeze their other offsets. The same matrix acts on each width-256 chunk in the band. Just as in [the paired substitution](../coverage/last.md#substituting-b0-for-the-larger-deficits), the chosen columns still supply u dimensions from at most $4lS$ pairs. The conditional cost is at most $4^{-u}A^l$. In particular we may take $l=h$. If $\theta$ is retained, columns need span only modulo $p_\theta$ on each chunk since that reading vanishes on $K'$. For $r=2$ in that case a single nonzero column modulo that line per active band suffices. Thus the cost is at most $2\cdot4^{-R}A^l$, with $l=1$ in this last case.

## The five parts of the failure bound

Write $N_j=(q^j-1)/(q-1)$. At $r=1$ there is no retention because the complementary dual space excludes a tuple supported on the retained direction. Every active band evaluates at the same point. Counting projective band coefficients and allowing the one evaluation of rank below t gives
$$
 2N_8 A (4^{-T}+(q+1)4^{-t}).
$$

Suppose $r=2$. Write $H_j$ for homogeneous binary forms of degree j, with the monomial order corresponding to successive coefficients. Then W is the annihilator in $H_{255}^*$ of $gH_{253}$ for some nonzero $g\in H_2$.

* For a rank-two band the [successive kernel argument](../strips/repair.md#counting-actual-digit-solutions) gives g whose multiples $gH_{508}$ vanish under that sequence. Every Hankel column therefore annihilates $gH_{253}$. The annihilator has dimension $256-254=2$ so it is W.
* Otherwise W is spanned by two point evaluations, including the retained one when needed. Take g the product of their linear equations.

This argument includes infinity, repeated roots and quadratics without a base-field root. For fixed g the sequences with Hankel image in W form a space of dimension two. Indeed products of $H_{253}$ and $H_{255}$ span $H_{508}$, so the condition is exactly vanishing on $gH_{508}$, of codimension two in $H_{510}$. With no retained evaluation there are at most $N_3$ choices of g up to scaling and $N_{16}$ projective tuples. With retention g vanishes at $\theta$ since some degree-253 monomial is nonzero there. This leaves $N_2$ possible quadratics. The evaluation functional $\ell_\theta$ now lies in the two-dimensional sequence space, leaving one complementary dimension per band and at most $N_8$ projective tuples. The value of $\theta$ has already been fixed. Thus the two costs are bounded by
$$
 2N_3N_{16}A^2 4^{d-8s},\qquad
 2N_2N_8 A 4^{d+T-1-8s}.
$$

When $r\ge3$ and $h\le2$, at most $2q^{32}$ tuples incur a total at most $4q^{32}A^2 4^{d+T-1-12s}$. For $h\ge3$ use $r\ge h$ and at most $2q^{16h}$ tuples at each h to add
$$
 4\cdot4^{d+T-1} v^3/(1-v),\qquad v=q^{16} A4^{-4s}.
$$
[The rational check](directions.py) verifies $0<v<1$ and all five allowances together for 121 choices of $\Delta,k$ through 20. The five component exponents are at least $41,195,219,2378,317$ respectively. Their sum in probability units is below $2^{-40}$.

Failure depends on $T_0$ and fixed maps only. On every successful $T_0$ fiber the remaining product coordinates are uniform conditional on the protected information by translation on $K'$. Pay the failure on the original clipped test and discard the success restriction only on the new nonnegative test. There is no assumption of independence between the words and the same tape from which they were read.

## Opening and other costs through fifteen

Apply the [erasure, root and frequency estimates](../overlap/opening.md#erasures-on-the-opening-bundles) on the comparison law. At $\Delta\le15$ use $11774+1024\Delta\le27134$ before the additional observations. The three quotas are 291, 311 and 424, respectively. The initial substitution used five whole early products. The subsequent observation uses only the four and a half appearing in the source. With 27 roots per coordinate, the summed good-point mean is below $2^{-108}$ and the nonzero guess-frequency allowance is below $2^{-127}$. The [log](directions.log) checks that adding the root loss, three times that mean, $480q^{-16}$ and the guess allowance gives less than $2^{-107}$ per character. It gives additional bias exponents 105, 86 and 67 for caps 16, 17 and 18, respectively.

In [block 14](../openings/opening.md) the same rank cap implies the local deficit bound of 55, hence exponent 96. In [block 29](../coverage/last.md#smaller-exclusions-through-nineteen-missing-ranks) apply exponent 95 with separate point, mask and boundary losses $2^{-29},2^{-41},2^{-120}$. Through twelve take $2^{-34}$ instead for the point. Pay the mask loss outside the fourth root as before. Finally apply [the shifted comparison](../shifted/rotation.md) to response blocks 6 and 7–9. Through fifteen the per-image B0 losses in blocks 6, 7–9 and 29 are respectively below $2^{-80}$, $2^{-2128}$ and $2^{-440}$. Each comparison concerns one target at a time.
