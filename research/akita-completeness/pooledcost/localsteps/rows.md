# Two directions for each group of observations

Fix a response block, target, nonconstant character and the earlier data as in [the row proof](../grouped/rows.md#which-observations-matter). All statements here refer to the same extended variable, one unselected mask tuple and the shared setup. Use the [additional opening costs](opening.md) where required. We keep the two mask copies only in the Cauchy–Schwarz bound for the original mean B.

After the choice of S below, write P for the absolute mean on the tape of the product for the two mask choices, with one conjugated. As in [the first translation](../grouped/rows.md#the-initial-pair-of-masks), for each residue r
$$
 B^2\le\mathbb E_{m,m'}P,\qquad P^2\le\mathbb E_v|\mathbb E_U F_v|.
$$
Here U is uniform after the first list, v is a translation preserving $O_r$ and inducing the uniform $\gamma$ on $\Gamma_r$. The phase of $F_v$ on r recomposes to the pairing of $\gamma$ with the digit rows times the mask differences. It depends only on $T_r(S)$ and $\gamma$. For any other class j the phase is affine on fibers of $O_j$. The rank comparisons below are on the full extended tape, with the same v for all rows.

## Conditional averaging

Write C for the other seven classes. For $G\subseteq C$, $W_G$ is the image on $T_r$ of variations preserving $O_s$ for $s\in C\setminus G$. Take an ordered partition of C. For three groups take $W=\bigcap_j W_{G_j}$ as in [the previous comparison](../grouped/rows.md#directions-and-their-cost). For two groups use the same definition with just two factors. For each choice form H as the direct sum of the individual row variations in the projection of W onto $T_r(S)$. For each group separately, lift H linearly to tape variations preserving all other observations in C. The lifts agree on $T_r(S)$.

Partition the base tape into the preimages of the cosets of H under $T_r(S)$. Each shift by any lift preserves each such part. The actual law there is uniform and projects to a product of uniform affine laws on the row variations. Apply the triangle inequality **before** the difference estimate, writing
$$
 |\mathbb E_U F_v|\le\mathbb E_\omega|\mathbb E_{U\mid\omega}F_v|
$$
for coset index $\omega$. The weights do not depend on v. Within each part use independent uniform increments in H. Use each lift once with three groups, or each lift twice with two groups. If t counts these shifts, the t successive Cauchy–Schwarz steps give
$$
 |\mathbb E_{U\mid\omega}F_v|^{2^t}
 \le \mathbb E_{h_1,\ldots,h_t,U\mid\omega}\Re(\partial_{h_t}\cdots\partial_{h_1}F_v).
$$
Use [CubeAverage.cube](../pool/modules/CubeAverage.lean) for three and [FourthAverage.box](../pool/modules/FourthAverage.lean) for four, identifying the affine fiber with its direction space. For every other class at least two of these shifts preserve its observation. Apply those two differences first on its factor. The affine phase disappears. Differences commute and distribute over factors.

On r, the remaining expectation is a product of nonnegative factors $G_i(\gamma)$ of modulus at most one, one per row at the fixed coset. Nonnegativity follows by fixing the first $t-1$ increments and averaging the last increment and the base. Take the $2^t$-th root **inside** the average on cosets and v. At each fixed coset, Hölder on the common $\gamma$ now gives
$$
 P^2\le\mathbb E_\omega\prod_{i\in S}
        \big(\mathbb E_\gamma G_i^{n/2^t}\big)^{1/n},
 \qquad n=|S|.
$$
This order is important for the three-group improvement. Moving the root outside first gives a weaker estimate.

## The powers on individual rows

Use the same lower bound g on the mean dimensions, the same $\kappa$, $h_i$ and the same codimensions $c_i$ as in [the grouped row estimate](../grouped/rows.md#row-estimates). In particular $c_i$ is the increment on removing row i from S at the chosen projection, so its contribution can depend on all of S. For unequal masks the rank supplied on free words is at least
$$
 r_i=(g_r-\kappa h_i-10c_i)_+ .
$$
The signed difference on each word recomposes to zero, independently of its order here. Remove the equations involving pivot words at the full cost $10c_i$ before using any independence. In the resulting system the free coordinates of the base and of the increments are independent uniform, even in the prescribed affine row coset. Equal masks supply zero rank.

Define $L_t$ by the following table. Each choice gives $\mathbb E_\gamma G_i^{n/2^t}\le2^{-L_t r_i}$.

| t | Moment gain |
|---:|---|
| 2 | [Parallelogram gain](../affine/rows.md#a-fourth-power-removes-the-tilt) interpolated at $n/4$, used for full conditioning |
| 3 | [Eight-corner gain](../grouped/corners.md#powers) interpolated at $n/8$, including zero at moment zero |
| 4 | $(335/1000)\min(1,n/16)$ |

The second-order case uses the previous full conditioning on all other classes, which leaves at most an affine tilt. For three increments use the existing independent copies at integer moments and log convexity. For four, orthogonality of the uniform $\gamma$ at moment one gives the probability of the equations before the indicated projection. On retaining only the equations on free words, the [local shift estimate](words.md) bounds this by $2^{-335 r_i/1000}$. Use concavity of the fractional power up to moment one. Above it use $G_i^{n/16}\le G_i$. This estimate holds at every coset, giving $P^2\le2^{-L_t\sum_i r_i/n}$.

## Two budget choices

For the third differences retain the [earlier mixture](../grouped/rows.md#directions-and-their-cost) with full conditioning weight $a=7/16$. For fourth differences take four choices of equal weight, so $a=1/4$. Use full conditioning and splits of the seven other classes of sizes $(1,6),(2,5),(3,4)$. The residue r and partitions of each size are uniform. For the increment means $d_j$ used there the sum of the four mean codimensions is at most
$$
 d_0+(d_1+d_6)+(d_2+d_5)+(d_3+d_4)
 \le 1024\delta+d .
$$
Each intersection costs at most the sum of the codimensions. The last inequality uses the random ordering identity, dropping $d_7\ge0$. Thus in either mixture the mean codimension of W is at most $a(1024\delta+d)$.

Write t for the order besides two. Choose a desired integer exponent y. Put
$$
 D_n=\frac{2a}{L_2}+\frac{2(1-a)}{L_t},\quad
 T(n)=\left\lceil(2y+1/2000)D_n\right\rceil.
$$
For each choice of class, partition and order we have $P\le 2^{-L\sum r_i/(2n)}$. Combine these inequalities on the **same** P with geometric weights equal to the original weights multiplied by $2/(LD_n)$. They sum to one. The result is $P\le2^{-\sum\bar r_i/(nD_n)}$.

Use the [earlier selection proof](../grouped/rows.md#choosing-the-same-s-for-both-estimates) separately for each mixture. For $h_*=\min h_i$, the ith increment cost is $10\bar c_i+\kappa(h_i-h_*)$. Sum the 44 prices
$$
 1_{2y\le100n}\,(g-\kappa h_*-T(n))_+,\quad n=1,\ldots,44.
$$
If their sum exceeds $10a(1024\delta+d)+\kappa\sum_i(h_i-h_*)$, [GroupedLoss.select](../pool/modules/GroupedLoss.lean) gives one nonempty S before either mask draw. Every unequal pair on a selected row then gives $\bar r_i\ge T(n)$. The same row mask collision probability $2^{-129}$ gives
$$
 B^2\le (2^{-129}+2^{-(2y+1/2000)/n})^n\le 2^{-2y}.
$$
This chooses S from the fixed linear data, independently of both copies, the particular translation and coset. Between mixtures we may take the better bound on B. They need not have the same S.

## Limiting case through twenty missing ranks

For block 9 with $\delta=20$ at the first target on both components, $g=2416$, $h_*=14$, $\sum_i(h_i-h_*)=16$ and $d=638$. The fourth-order choice at y equal to 54 gives 53,702 against 53,307. The margin is 395. Increasing y to 55 would give a negative margin of 64 for this choice. At the next two targets the fourth-order exponents reach 82 and 146. [LocalStepBudget.total and twenty](../pool/modules/LocalStepBudget.lean) check the first sum and selection with this cost ceiling. [row_rates.py](row_rates.py) checks both choices, the earlier comparison and the ordered list for all 252 block and deficit pairs in the range. It reports the [minimum leading exponents](row_rates.log) on both components.
