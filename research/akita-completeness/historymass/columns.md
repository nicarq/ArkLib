# An L3 pass bound with the prices of 126 images removed

Use [the fixed request experiment](README.md#experiment). At a reached history $h$, write $q_3(h)$ for the probability that **one** unfiltered L3 draw fails the coefficient test. Let $E_j$ be the physical squared norm in column $j$ across all twelve rows. The [signed-tail table](../slices/support.md#exact-comparison-for-the-signed-tail) with scale $S=512\cdot10^9$ gives
$$
 S q_3(h)\le\sum_{j=0}^{511} C(E_j).
$$
Here $C$ rounds energy up to the next multiple of 50, including equality, using $S$ at and above 142,500. It already accounts for the colex prefix, signed negacyclic rotations and first excluded integers 496 and $-529$. It uses no independence between rotations.

## Separating a column without conditioning on its other entries

Use the 126 designated images in the [23 local groups](../foldlaw/argument.md#integrating-the-eight-blocks), including zero sources. There are nine groups of ten images, eight of three and six of two. Selections may use the earlier local observations allowed in that proof. They cannot use the prices of the images about to be bounded. Outside the inherited rank and activation exception of reached mass less than $2^{-91}$, the outputs of each group on **its own** one-proposal fibers are uniform field words or identically zero. Conditioning jointly on all observations could destroy this property.

The $1008=8\cdot126$ designated packed cells cost $x$ each. The independent reference cell has 32 squares of weight one and 96 of weight two from uniform logical digits in $[-8,7]$. Its mean is $\mu=4816$. Let $m_j$ count the designated cells in column $j$ and $e_j$ be the energy of everything else there. The T2 range 3,312 through 5,711 meets any column at most five times, so $m_j<6$. In particular $e_j$ includes the actual L2 response, partials, all 174 undesignated images at their positions and the compression suffix. It can depend on all the designated cells.

Build an increasing convex majorant $F$ as follows. Starting from $B_0=\sigma_0=0$, put $\sigma_i=\max(\sigma_{i-1},C(50i)-B_{i-1})$ and $B_i=B_{i-1}+\sigma_i$. Interpolate the values $B_i$ at $50i$, extending by zero on the left and by the last slope on the right. Evaluate this interpolation at $E+50$ to define $F(E)$. The shift ensures domination even immediately after a table jump. [Checks](checks.py) compare the cover with every integer energy through 142,500 and verify the last slope is nonnegative.

For a fixed center $r$ define
$$
 \begin{aligned}
 \bar E_j&= e_j+m_j\mu,\\
 A_{r,j}&=\left\lceil (6-m_j) F\left(r+\frac{6(\bar E_j-r)}{6-m_j}\right)\right\rceil,\\
 g_r(x)&=\left\lceil F\left(r+6(x-\mu)\right)\right\rceil,\qquad
 A_r=\sum_j A_{r,j}.
 \end{aligned}
$$
Average the $m_j$ arguments of the cell terms and $6-m_j$ copies of the exterior argument. Their average is exactly $E_j$. Jensen gives $6C(E_j)\le A_{r,j}+\sum_{x\text{ in }j}g_r(x)$. Thus
$$
 6S q_3(h)\le A_r(h)+G_r(h),\qquad G_r=\sum_{\rm designated}g_r(x).
$$
[Six-point Jensen and the centering identity](HistoryMass.lean) require convexity and the sum of the six arguments. This step is deterministic. It does not condition on $e_j$ or treat it as independent of $G_r$.

## Charging the designated cells under the reached law

For a proposed pass floor $p$, require $A_r\le 2064 F(r)$. The number $2064=6\cdot512-1008$ is the total exterior multiplicity. The test is sufficient whenever every $\bar E_j\le r$, since $F(r)$ is integral at these centers. It allows some larger columns too. If the test passes but $1-q_3<p$, then
$$
 G_r>L_r=6S(1-p)-2064F(r).
$$

For tilt $v$, put $a=1+v/10^{10}$ and $M=\mathbb E a^{g_r(X)}$ for one independent reference cell $X$. Use the original one-draw submeasure of reached, locally good histories. By Hölder with 23 equal weights,
$$
 \mathbb E[{\bf1}_{\rm good\ reach}\ a^{G_r/23}]
 \le\prod_{b=1}^{23}\left(\mathbb E[{\bf1}_{\rm good\ reach}\ a^{G_{r,b}}]\right)^{1/23}
 \le \rho\, M^{1008/23},\qquad
 \rho=\frac{q}{q-99\cdot1280}.
$$
For the second inequality, in factor $b$ keep only that group's necessary local observations and restrictions. Uniform outputs inject into the full base-16 grid with density at most $(2^{32}/q)^{1280}\le\rho$ for up to ten images. That grid factors across the eight cells of each image. A zero source costs no more because $g_r$ is increasing. This argument never uses 23 simultaneously independent groups. Returning to first-success histories costs 1.009. Thus, outside the common rank exception, the reached mass of $G_r>L_r$ is at most
$$
 1.009\rho\left(M^{1008}a^{-L_r}\right)^{1/23}.
$$

[Exact parameters and output](columns.log) use the following six choices. The last column bounds that moment term alone. [Integer arithmetic](columns.py) raises both sides to the 23rd power, rounding the numerator up and denominator down on a $2^{-160}$ grid. [Direct multiplication](checks.py) independently recovers the entire 14,337-entry cell histogram.

| $r$ | $v$ | $p$ | $L_r$ | Moment term below |
|---:|---:|---:|---:|---:|
| 46,000 | 25 | 3/5 | 659,655,880,320 | $2^{-48}$ |
| 47,500 | 25 | 1/2 | 758,199,602,208 | $2^{-42}$ |
| 49,000 | 20 | 33/100 | 1,011,179,155,056 | $2^{-45}$ |
| 50,000 | 20 | 1/5 | 1,191,237,978,576 | $2^{-49}$ |
| 51,000 | 20 | 2/25 | 1,303,747,537,392 | $2^{-40}$ |
| 51,500 | 19 | 1/50 | 1,344,769,835,808 | $2^{-33}$ |

Take the largest passing floor $p_*(h)$, or zero if none passes. Union over the six choices, paying the common exception once. The reached probability that $1-q_3<p_*$ is below $2^{-32}$. This is a statement about the joint event, with no division by the chance of passing any test. [The joint calculation](README.md#what-remains) also includes exhaustion where $p_*>0$ and the image tail within the same numerical ceiling.

## Three controls on the actual layout

[Rebuild](cases.cpp) the constant, alternating and eight-pattern fixtures with the [corrected response radix](../reference/stage.py), and check each full S3 tensor against the [previous hashes](../shifts/hashes.tsv). For each column retain all choices in blocks 12, 13 and 16–22. Allow each position in the other fourteen designated groups to be chosen or omitted independently and maximize the exterior price. This enlarges the legal set of choices. The denominator $2064F(r)$ is for an actual legal selection. [Results](examples.log) round the ratios and the direct fixed-input failure ceilings upward.

| Fixture | Upper ratio $A_{46000}/(2064 F(46000))$ | Direct upper bound on $q_3$ using every cell | $T_9$ | All 96 image energies summed |
|---|---:|---:|---:|---:|
| Constant | 0.8798 | 0.2133 | 937,199 | 11,067,619 |
| Alternating | 0.8903 | 0.2165 | 926,868 | 11,057,642 |
| Eight patterns | 0.9029 | 0.2164 | 924,312 | 11,109,811 |

The direct bound uses $\sum_j F(E_j)/S$ and needs every actual price. The new test hides 126 prices. All three examples qualify at the strongest floor. They use a common setup tape and do not estimate a probability over tapes. For each row the physical and logical T3 energy sums agree. Direct coefficient calculations check four rotations in each of row 9's eight products independently of the convolution routine.
