# Charging individual and simultaneous hinge bounds

Use pooledcost/law.md and pooledcost/carried/pricing.md under the locked fixed-request experiment. At a reached L2 prefix the 512 column prices are charged on one prospective draw. Keep the original binary and opening treatment, including the four-word exception, before applying any of the following convex comparisons. With the same bands i, copies $m_i$ and binary caps $b_i$, let
$$
 e=\lfloor s_j/m_i\rfloor,\qquad u_e=m_i(e+1)-1+b_i.
$$
Here $s_j$ is the actual image energy sum, and the original W satisfies $W_j\ge m_i(p_i(e)-1)$. Use the increasing convex guide $K_i$ in the cited price proof. [settle.py](billing/settle.py) starts from those four-word and direct tables, raises successive ordinates if needed to make their consecutive differences nondecreasing, and checks the Lipschitz ceiling $L=14246000$. The grid spacing is 50 energy units and interpolation on this grid is linear. The point was integrated once at a fixed mask vector, after replacing the binary energy by its cap.

For one middle pair take the average of the prices computed by doubling each of its two actual channels. Convexity in the pair sum justifies this at every realization of the other quantities. In one doubled comparison let $X=2M$, and let Y be the other energies under consideration, apart from the fixed $u_e$. With both low sides treated by their hinge estimates take $\Phi(w)=K_i(u_e+w)$. Alternatively leave one opposite low B outside Y. For any $r\ge0$ take
$$
 \Phi(w)=\max(K_i(u_e+w),K_i(u_e+w+14336)-14336r).
$$
The original price is then at most $\Phi(X+Y)+rB$ by the endpoint chord. The integrated fee can use the corresponding earlier estimate of the actual mean of B. This step is [OrdinaryAtom.compare](../pool/modules/OrdinaryAtom.lean) or the old CappedEnergy.endpoint. Both choices of $\Phi$ are increasing convex with the same Lipschitz ceiling.

## Using the simultaneous tests

Let $X^*,Y^*$ be decreasing step functions on a common unit interval. Use the middle class table from [method.md](method.md) for X. Use the sum of the other decreasing proxies in the old comparison for Y, with the high term treated below. For a hinge bound $\mathbb E(X-t)_+\le b$, every event of probability p has X integral at most $tp+b$. Taking the lower envelope of these lines defines the comparison integral curve. The slopes are nonnegative and nonincreasing. Move each slope break upward to a multiple of $10^{-9}$, enlarging the integral curve. All resulting X atoms are among $t_j=896j$, $0\le j\le32$. In particular
$$
 \Delta_j=\mathbb E(X^*-t_j)_+-\mathbb E(X-t_j)_+\ge0.
$$
For Y the same event argument permits an additive error $\varepsilon$ as in the old marked proof. Every increasing convex polygon of Lipschitz constant L then costs at most its integral on $Y^*$ plus $L\varepsilon$, by its nonnegative linear and hinge decomposition. This comparison uses the event of the actual summed energy being above a knot. It assumes no independence.

For $1\le j\le32$, let $y_j$ be the right-hand value of $Y^*$ at the mass of $X^*\ge t_j$, using the last value at one. Define
$$
 a_j=\frac{\Phi(t_j+y_j)-\Phi(t_{j-1}+y_j)}{896}.
$$
Both $t_j$ and $y_j$ are nondecreasing in j, so the slopes $a_j$ are nonnegative and nondecreasing. Let A be the continuous polygon on $[0,28672]$ with $A(0)=0$ and slopes $a_j$. Put
$$
 B_*(y)=\max_{0\le j\le32}\{\Phi(t_j+y)-A(t_j)\}.
$$
This is an increasing convex polygon of Lipschitz constant at most L. Interpolation gives $\Phi(x+y)\le A(x)+B_*(y)$. At almost every aligned pair of proxy atoms this is an equality. Indeed when $X^*\ge t_j$, one has $Y^*\ge y_j$, and the j-th increment of $\Phi(t_j+Y^*)$ is at least the corresponding increment of A. For $X^*<t_j$ the reverse inequality holds. Thus the maximizing knot is the actual atom $X^*$. The positive-part form of the same calculation is checked by [JointHingeBudget.supporting and contact](../pool/modules/JointHingeBudget.lean).

On a middle class, any certified weighted upper bound g′ gives
$$
 \sum_j w_j \Delta_j\ge
 g=\sum_jw_j\mathbb E(X^*-t_j)_+-g'.
$$
For any nonnegative numbers $q_w$ satisfying $\sum_w q_w w_j\le a_{j+1}-a_j$ at every interior knot, expansion of A in hinges gives
$$
 \mathbb E\Phi(X+Y)\le
 \mathbb E\Phi(X^*+Y^*)+L\varepsilon-\sum_w q_w g.
$$
Here the linear part of A also has a nonnegative saving that can be discarded. [JointHingeBudget.debit](../pool/modules/JointHingeBudget.lean) proves the finite subtraction. In [score.cpp](billing/score.cpp) keep only positive savings. For one support interval choose
$$
 q_w=\frac{1}{50\cdot896}\min_{j:w_j>0}\left\lfloor
 50\cdot896\,(a_{j+1}-a_j)/w_j\right\rfloor .
$$
Take disjoint intervals by the usual dynamic program that either skips a right endpoint or adds the best earlier value before the interval's left endpoint. This gives a feasible choice. The price need not be optimal. In code X and Y masses and the weighted savings g are stored on the $10^9$ scale, the guide numerator on the 50 scale, and the final subtraction has denominator $896\cdot50\cdot10^9$. All price sums are rounded upward.

## A separate spectral rate for high energy

The high inputs are the 60 S2 cells at $p+512k$ with $p=171(j-2)\bmod512$. Write U for their total packed energy and
$$
 R^2=\frac1{128}\sum_{\zeta^{128}=-1}\left(\sum_x|x(\zeta)|^2\right)^2,
 \qquad W=R/8 .
$$
In this section W denotes the spectral quantity only. Parseval and the conjugate pairs give $0\le W\le U$. The spectral norm is subadditive over disjoint cells by the triangle inequality.

On the independent 128-digit grid for a single live T1 cell let $\mu(\zeta)$ be its mean evaluation and Y its centered evaluation. The 128 logical balanced digits have mean $-1/2$, variance $85/4$, centered third moment zero and nonpositive fourth cumulant. The rows of the physical packing are orthogonal. Their squared lengths $w_i$ equal one at 0 through 15 and 64 through 79 and two elsewhere. For the complex coefficient vector a of the logical digits in one evaluation,
$$
 \sum_l |a_l|^2=224,\qquad \sum_l a_l^2=\sum_iw_i\zeta^{2i}=0,
$$
by cancellation at distance 64. Consequently $\mathbb E|Y|^2=4760$, $\mathbb E Y^2=0$ and $\mathbb E|Y|^4\le2\cdot4760^2$ by expanding into independent pairings and the single-site fourth cumulant. The average of $|\mu|^2$ is 56 by the packing norm. Conjugacy bounds the average of $|\mu|^4$ by $64\cdot56^2$. Thus
$$
 \mathbb E R^2\le 2\cdot4760^2+4\cdot56\cdot4760+64\cdot56^2 .
$$
On its own successful projection a live cell's grid density is at most $(2^{32}/4294967197)^{128}$, so the nonnegative square comparison and Cauchy give $\mathbb E W\le854$. Its energy price is 4817, giving a saving of 3963 for W. An inactive cell contributes zero to both. For every counted T1 position we may use this pair of prices, including positions retained conservatively as possibly live. The other cells use their energy upper bounds for both. The projection is shifts/argument.md through row 108, and used on row 109 only with the full-word hypothesis of pooledcost/lastrow/README.md. [levels.py](billing/levels.py) checks the inequalities. [audit_projection.py](billing/audit_projection.py) independently contracts the packing matrices to give the sharper single-grid value $\mathbb E R^2=46244792$.

Suppose $U\le h$ on the good event, for an h fixed before setup. The high comparison of pooledcost/capped/high.md has the upper event expression
$$
 m(U)p+s(W)\psi(p),\qquad m(U)=296+.001286U,\qquad
 s(W)=\frac{189}{155}(11+.00112W).
$$
It uses the old second and fourth bounds before replacing R by $8U$. Here $\psi$ uses one common finite list of positive parameters, including the cap parameter at every vertex. At each vertex use upward integer roundings M and S′ of m and s and the same clipped event envelope as in the cited comparison. Permit the error
$$
 \varepsilon=27(1.774 S')^4/(256(28672-M)^3)
$$
from the fourth-moment line with parameter $(28672-M)/S'$. With $0\le W\le U\le h$, the vertices are $(0,0),(h,0),(h,h)$, with weights $1-U/h,(U-W)/h,W/h$. They are indexed by $0,-h,h$ in the programs. Affinity and $\psi\ge0$ show that the weighted sum of vertex proxies and errors dominates every actual high event integral. When using just two vertices, first set $W=U$ in this inequality.

The weighted subtraction above also respects this interpolation. On the common proxy interval let $Y^*_\lambda=\sum_i\lambda_iY_i^*$ be the mixture of the three aligned step functions. Use $A=\sum_i\lambda_i A_i$, and construct $B_*$ by the same maximum with this A. Then
$$
 B_*(Y^*_\lambda)\le\sum_i\lambda_i B_{*,i}(Y_i^*)
$$
by convexity of $\Phi$ and the maximum inequality. The savings from each vertex apply to the common X law. Integrating gives the weighted price comparison including the errors. Thus the algorithm can optimize the saving separately at every vertex.

## Checking image maxima and count prices

At an image endpoint e evaluate the vertex price before subtracting the image term. The original conditional price is convex in e before rounding or any optimization. A chord between verified upper endpoints therefore suffices throughout that interval, even if different endpoint certificates are used. Subtract $s m_i(p_i(e)-1)$ at every actual integer e. To check one chord maximum, the lower convex hull of the points $(e,p_i(e))$ suffices. [score.cpp](billing/score.cpp) uses the monotone differences of its slopes. It splits intervals at multiples of 64 until the upper price is below an attained bound or the interval has width 64. No convexity of the optimized upper numbers is assumed. [audit_prices.py](billing/audit_prices.py) checks independent certificates for 48 maxima over all six middle classes by scanning every integer in the chord and subdividing whenever needed. The tests include positive, negative and zero high indices, marked inputs, tensor offers and both image bands with and without openings.

For each branch and fixed high ceiling h the program proposes a nonnegative set of rates against
$$
 T,T^2,\ldots,T^{12},\omega,\omega^2,U,W .
$$
The moment bounds for the first fourteen coordinates are those of [signed.md](signed.md). The last two rates are denoted $b,c$. For every $N,J$ and every high vertex take the conditional price less these sixteen contributions. Its maximum is an admissible intercept. The count program uses every feasible count pair, with the actual signed contribution at that pair. The minimum of the fine and sector offers is taken before this maximum. The high cap error multiplied by L is added to each vertex beforehand. The full calculation is exact on denominator $64^{12}$, and [audit_prices.py](billing/audit_prices.py) also checks each individual $(N,J)$ at each vertex. Floating-point optimizers only propose coefficients.

For an integrated upper $\widehat U$ and n usable T1 cells the resulting charge is the intercept plus the first fourteen moment products plus
$$
 (b+c)\widehat U-3963c n.
$$
[SpectralDebit.simplex and charge](../pool/modules/SpectralDebit.lean) check the vertex interpolation and this last arithmetic step, with means taken after reducing to the corresponding nonnegative contributions. [SpectralDebit.windows](../pool/modules/SpectralDebit.lean) checks the two-square comparison used on the separate bit windows. The earlier two-vertex prices and tensor alternatives are also computed with the new middle upper bounds, retaining the separate nonnegative tensor coefficient. All image-zero floors and error payments are kept through selection as detailed in [activity.md](activity.md).
