# Allowing different changes on the other seven classes

Fix a response block $b=0,\ldots,11$, a target in that block, a nonconstant character of that target and one passing L0 proposal as in [the original translation](../residues/translation.md). The estimate concerns the extended response on one raw proposal. For blocks 6–9 use the independent B0 comparison first, with its [separate failure cost](opening.md). The argument for the other eight blocks is local. Denote by $\delta$ the sum of the two deficits on the 128 native labels of the block. Use all 128 labels including the unused words.

Here are the two features of this argument.

1. Three changes of the tape can vary different classes of the seven other observations. Their effects on those classes disappear in the third difference. The native words then have fewer equations.
2. There is also a second-difference comparison with more equations. Each comparison bounds the same mask-pair correlation. We choose the powers for combining these bounds so that a remaining scalar equation has the same cost in all of them.

## Which observations matter

Use the [two lists](../residues/translation.md#linear-measurements-from-the-suffix). After fixing the first list, identify the uniform tape fiber with its direction space U. The second list has fixed linear parts there. Assign each entry of the second list to its residue class modulo eight. For class r put $O_r=(T_r,A_r)$, where $T_r$ is its 32,768 native words and $A_r$ its second-list entries. Use the linear parts when speaking of a kernel. Let $d$ be the cost of both lists. We use the following table from [the layout count](../residues/ledger.py).

| Block | First list | Second list | d | a |
|---|---|---|---:|---:|
| 6 | empty | high A0 | 2047 | 256 |
| 7 | empty | high D0 | 255 | 32 |
| 8 | reduced D0 | high F and H, reduced F | 638 | 304 |
| 9 | reduced D0, reduced F and H | high G and I | 638 | 528 |
| Other response blocks | empty | empty | 0 | 0 |

For fixed L1 masks the source on each class is a function of $O_r$ and the fixed inputs. This uses the alignment of digit layers, of the suffix and of the mask strides. In the source pairing the coefficient $K_r$ of this function is affine on U. The 44 rows of masks with native data in this block consist entirely of native slots in its window. In particular for blocks 6–9 the suffix in row 109 is outside those rows. All positions and the product-to-row assignments are checked in [layout](../affine/capacities.py) and [the ledger](../residues/ledger.py).

## The initial pair of masks

Choose a nonempty subset S of those 44 rows using just the linear data, as specified below. Fix all masks outside S. For the extended character $f_m$ with the remaining masks m, put $B=|\mathbb E_{U,m} f_m|$. Pair just these masks by Cauchy on U to get
$$
 B^2\le \mathbb E_{m,m'} |\mathbb E_U f_m\overline{f_{m'}}|.
$$
In the formulas below fix a pair, and call the absolute inner mean P. For any class r take the translations v of the [affine comparison](../affine/rows.md#geometry-and-conditioning). They preserve $O_r$ and the first list, produce zeros off complete slots on r and triples $(\gamma,16\gamma,256\gamma)$ on its complete slots. Their uniform image is $\Gamma_r$. Write $g_r=\dim\Gamma_r$. By Cauchy on translation cosets,
$$
 P^2\le\mathbb E_v|\mathbb E_U F_v|,\qquad
 F_v(U)=(f_m\overline{f_{m'}})(U+v)\overline{(f_m\overline{f_{m'}})(U)} .
$$
Every r gives this same left side. There are two parts of the phase of $F_v$.

* On r the phase is exactly the pairing of $\gamma$ with the sum of original digit rows times their mask differences $\mu_i$, over $i\in S$, restricted to complete slots. The complete triples recompose the three ordinary digits even when the extension uses a high digit outside the pass range. All terms outside S cancel. Only $T_r(S)$ appears here. In particular we need no further fixing of $A_r$ in this phase.
* For $s\ne r$ the phase is affine on any fiber of $O_s$. At fixed v both source values in the difference are known on this fiber. This follows from the fixed linear parts of $O_s$ on the first-list fiber, even when the translated observations differ.

## Directions and their cost

Let $C$ be the other seven classes. For $G\subseteq C$ let $W_G$ be the image on $T_r$ of changes to U that preserve $O_s$ for all $s\in C\setminus G$. Write $E_G=W_G^\perp$ for the scalar equations on that image. Thus $E_{G\cup H}$ is contained in both $E_G$ and $E_H$. We will use either $W_\varnothing$, called the full conditioning, or
$$
 W=W_{G_1}\cap W_{G_2}\cap W_{G_3}
$$
for a partition of C. The codimension is the dimension of the sum of the three equation spaces. These are full native spaces, before any rows are selected.

For a set A of classes put $D(A)=\sum_{s\in A}\dim(\text{ambient }O_s)-\operatorname{rank}(O_A)$ on U. This is nondecreasing and $D(\text{all})\le 1024\delta+d$. Indeed the unrestricted native deficit is $1024\delta$, the first list cuts that image by at most its length and the second list adds no more than its length to the ambient dimension. For $0\le j\le7$ let $d_j$ average
$$
 D(\{r\}\cup(C\setminus G))-D(C\setminus G)
$$
over uniform r and uniform size-j G. A random ordering, inserting r with j classes still to follow, gives $\sum_j d_j=D(\text{all})$. Each increment bounds $\dim E_G$ because projecting the corresponding conditional image of $O_r$ onto $T_r$ cannot raise its deficiency.

Use a uniform choice of r, then a uniform ordered partition of the indicated sizes. Average codimensions with the following weights, before taking the powers for the correlations.

| Choice | Weight in sixteenths | Upper bound on mean codimension |
|---|---:|---:|
| Full conditioning | 7 | $d_0$ |
| 2, 2, 3 | 2 | $2d_2+d_3$ |
| 1, 3, 3 | 4 | $d_1+2d_3$ |
| 1, 2, 4 | 3 | $d_1+d_2+d_4-d_3$ |

For the last row the saving needs care. To subtract $d_3$, first apply the whole argument **to the extended spaces on $O_r$**, before projecting to $T_r$. On those spaces the codimensions are the actual increments of D. The equations for $G_1\cup G_2$ are common to the first two summands, giving the saving by [GroupedLoss.shared](../pool/modules/GroupedLoss.lean). The projection of the intersection of the extended spaces is contained in W. Thus its codimension before projection bounds the one we need. One may also use the actual mean dimensions of the native equation spaces throughout the four rows and upper bound their sum by $D(\text{all})$.

In the weighted sum the coefficients on $d_0,\ldots,d_4$ are $7,7,7,7,3$ before division by 16. In particular the mean codimension is at most
$$
 (7/16)(1024\delta+d).
$$
This is [GroupedLoss.mixture](../pool/modules/GroupedLoss.lean). No rank profile is assumed for the dependence among the classes.

## Taking differences

For any one choice of W, write $c(S)$ for the codimension of its marginal on $T_r(S)$. Write $c_i=c(S)-c(S\setminus\{i\})$ on row i. This is the codimension of variations of i alone in that marginal. It follows either by restricting equations to that row or subtracting the two projection dimensions. In particular c is monotone. The direct sum H of all these individual variation spaces lies in the marginal on S. The marginal of the actual base variable $T_r(S)$ contains that space in its directions. Partition this base law into cosets of H. Within a coset the base words of different rows are independent and uniform on the corresponding affine row spaces.

In the three-group case take a linear lift of H to U for each of the three groups, preserving the observations outside the group in C. These lifts exist separately by projection of W. They need agree only on $T_r(S)$. With independent uniform elements of H take the three corresponding shifts $h_1,h_2,h_3$. For $\partial_h f(x)=f(x+h)\overline{f(x)}$,
$$
 |\mathbb E_U F_v|^8\le
   \mathbb E_{h_1,h_2,h_3,U}\Re\partial_{h_3}\partial_{h_2}\partial_{h_1} F_v .
$$
This is [CubeAverage.cube](../pool/modules/CubeAverage.lean). The differences commute and distribute over factors of the character. Every other class has at least two shifts preserving its observation. On the common fiber its phase is affine, so its double difference is identically one. The third difference of one remains one. This is why the three shifts need not preserve the same classes.

On r, after fixing the base coset, the result is a product of row factors $G_i(\gamma)$. This factor is the mean third difference of the digit character of row i on its affine space, with all three increments uniform and independent on its directions. The base and the three increments now factor across rows. Each factor is real and nonnegative. For instance average over the base and the last increment first. They give the squared modulus of the mean second difference with the other two increments fixed.

For the full conditioning we can instead expose $O_s$ for all $s\ne r$ inside the U average. The phase outside r is affine. Averaging it further on fixed $T_r(S)$ gives zero or an affine tilt by a linear lift. As in [the parallelogram argument](../affine/rows.md#a-fourth-power-removes-the-tilt), the fourth power of the inner absolute mean is bounded by the corresponding product of nonnegative second-difference means $G_i$ on the row cosets. There is no need to expose the second list on r. The averaging over the other classes and the row cosets uses weights independent of v.

## Row estimates

The layouts have $J=20$ or 21 complete slots, with $h_i$ complete native groups in row i. For targets ordered by decreasing z and indexed from one at j, let
$$
 z_*=\min(16384+128\delta,\lfloor32768/j\rfloor).
$$
Write $m=1$ on both character components and $m=2$ on a single component. Use $\kappa=32$ and 20 respectively. By the [residue average](../residues/shifts.md) and the [ordinary boundary calculation](../affine/boundary.md), a lower bound g for the **mean** of $g_r$ is
$$
 256J/m-\left\lceil (z_*+D_*)/(8m)\right\rceil,\qquad
 D_*=\begin{cases}
 1024m+\lfloor(32768-z_*)/(128/m)\rfloor & b=6,\\
 512\,1_{m=1}+8ma & b\ne6 .
 \end{cases}
$$
These arguments use the local rank only in the displayed bound on z. The sum of the ten intersections is at most 32,768 because the target addresses are disjoint.

On a row with nonzero mask difference the character equations on the first ten signed digit sums per word have rank at least
$$
 r_i=(g_r-\kappa h_i-10c_i)_+ .
$$
Indeed every signed sum from a second or third difference recomposes to zero. The formal annihilator on each word is the geometric coefficient string. The nonzero mask difference is a unit that preserves the class, with the same shifted disjointness on one component as in [the translated calculation](../residues/translation.md#counting-independent-adjacent-differences). As in [the affine row proof](../affine/rows.md#a-fourth-power-removes-the-tilt), we restrict to equations vanishing on all $c_i$ pivot words. This costs at most $10c_i$ dimensions by [AffineMaskRows.eliminate](../pool/modules/AffineMaskRows.lean). The remaining equations involve only independent uniform free words. On those words the base and increments are independent uniform, also on a fixed base coset.

Put $n=|S|$. For full conditioning let $L_2$ be the [interpolated gain](../affine/rows.md#recombining-rows) at moment $n/4$. For the partitions let $L_3$ be the [cube gain](corners.md) at moment n. In the two cases respectively,
$$
 \mathbb E_{\gamma}G_i^{n/4}\le 2^{-L_2 r_i},
 \qquad \mathbb E_{\gamma}G_i^n\le 2^{-L_3 r_i}.
$$
For equal masks simply bound the factor by one. In each case apply Hölder with n exponents to the row factors in the bound for $P^2$. In the three-group case first move the eighth root outside the coset and v averages by concavity. The resulting product has n factors and uses moment n. This choice is conservative. A possible refinement would use a fractional moment at $n/8$ separately on each coset. Here the bound uses only moment n.

For unequal masks let $R$ sum the row ranks $r_i$, omitting the rows with equal masks. The two conclusions are
$$
 P^2\le2^{-L_2 R/n}\qquad\text{or}\qquad P^2\le2^{-L_3 R/(8n)}.
$$
The value of R is specific to the conditioning or partition and class. The averaging uses the same $\gamma$ across rows. Uniform v has uniform image in $\Gamma_r$, even if the tilt depends on v.

## Choosing the same S for both estimates

Let bars denote the average using the four weights in the table and uniform r and partitions within each choice. Put
$$
 H_n=\frac{7(2/L_2)+9(16/L_3)}{16},
 \quad T(n)=\lceil(2y+1/2000)H_n\rceil
$$
for a desired integer exponent y. The sharper of the bounds for the same P can always be used. In particular take their geometric mean with weights proportional to their table weights multiplied by $2/L_2$ for full conditioning or $16/L_3$ otherwise. Taking square roots for P yields
$$
 P\le2^{-\bar R/(nH_n)}.
$$
This is the identity checked by [MixedPowers.mixed](../pool/modules/MixedPowers.lean). The full-conditioning moment already includes the fourth root in the power $n/4$.

Let $h_*=\min h_i$. Use the monotone cost and prices
$$
 C(S)=10\bar c(S)+\kappa\sum_{i\in S}(h_i-h_*),\qquad
 p_n=(g-\kappa h_*-T(n))_+
$$
with zero price if $2y>100n$. At all 44 rows the cost is at most
$$
 (70/16)(1024\delta+d)+\kappa\sum_i(h_i-h_*).
$$
The test is that the sum of the 44 prices strictly exceeds this upper bound. Scale by a common positive denominator so all costs become integers. [GroupedLoss.select](../pool/modules/GroupedLoss.lean) then gives a single nonempty S such that every row costs strictly less than the price for its size n. Indeed one can repeatedly delete a row whose cost increment reaches the price. Deleting everything contradicts the strict budget. Consequently $2y\le100n$ and $\bar r_i\ge T(n)$ for every unequal mask pair on row i. This S is fixed before drawing any of those masks.

Finally $B^2\le\mathbb E_{m,m'}P$. On each row the independent masks agree with probability $2^{-129}$. Thus
$$
 B^2\le\left(2^{-129}+2^{-(2y+1/2000)/n}\right)^n\le 2^{-2y}.
$$
For the last step divide each term in parentheses by $2^{-2y/n}$. The first ratio is at most $2^{-29}$. The chord bound $2^{-x}\le1-x/2$ on $[0,1]$ and $n\le44$ suffice for the second. These estimates are uniform over the earlier allowed fibers and the other mask values.

[The rank check](group_ranks.py) tests all 12 blocks, both component cases, ten targets and local deficits 0–20. The rows beyond 15 are linear and probability comparisons for the extended image assuming the required B0 substitution where applicable. At local deficit 15, block 9, index one, the test for $y=53$ uses $g=2496$, $h_*=14$, total price 70,535 and charge at most $282013/4$. The margin is $127/4$. [MixedPowers.total and fifteen](../pool/modules/MixedPowers.lean) check the total and subset implication. They use $A=8000L_2$ and $C=2000L_3$. The required rank is the ceiling of $(4000y+1)(7C+18A)/(2AC)$.

The direction comparison uses only the rank deficit as an upper bound on total loss. On a particular input the actual increment sums and their overlaps can be used directly. The Lean results check the finite averaging, linear dimensions and selection implications. The correspondence to the sampler, the row decomposition and the digit count remain mathematical arguments and executable checks.
