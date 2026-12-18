# Bounding the high digit on the shared setup

Use the [fixed inputs, ideal tape and first-passing experiment](../rotloss/prices.md#statement). Norms here average over the actual earlier draws, setting the variable to zero off the relevant event at the L2 prefix. For a nonnegative term we can retain just the hypotheses its own proof requires and use [one prospective draw per earlier search](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) at cost $251/250$ on its expectation. A different term can expose different information on the same tape.

## Autocorrelation of a set of cells

A physical pair $r,r+512$ uses 60 packed real vectors of length 128. For a subset $S$ let
$$
 U(S)=\sum_{x\in S}\|x\|^2,\qquad
 R(S)^2=\sum_{d=0}^{127}\left(\sum_{x\in S}\sum_{i=0}^{127}x_i x_{i+d}\right)^2,
 \qquad x_{i+128}=-x_i .
$$
Count repeated cells with multiplicity. At each odd 256th root $z$ put $B_S(z)=\sum_{x\in S}|x(z)|^2$. Negacyclic Parseval gives $R(S)^2=128^{-1}\sum_z B_S(z)^2$ by multiplying each polynomial by its adjoint. The mean of $B_S$ is $U(S)$. The 64 conjugate pairs have equal values, hence $U(S)\le R(S)\le8U(S)$. The triangle inequality permits splitting $R$ over any partition of the cells.

Let $T$ be the [weighted trace](../shortspan/cost.md#two-tests-on-the-same-integer-array). At each frequency the two channels across the 30 blocks have a positive semidefinite two-by-two Gram matrix. The sum of its squared entry magnitudes is at most its squared trace, $B_{\rm all}(z)^2$. Apply Parseval to each entry and use the largest lag weight 416. Thus $T\le416R({\rm all})^2$. This retains cross-cell terms even for identical cells. See [twoChannels, conjugatePower and traceScale](PairEnergy.lean).

Use the [raw sign calculation](../powers/argument.md#the-raw-quadratic-form). Conditional on the L2 prefix, let $Z$ be fresh weighted raw energy less its trace given the supports. Its mean is zero. The second and fourth norms of $3Z/126976$ are at most $a$ and $2a$, where
$$
 a=\kappa R({\rm all}),\qquad \kappa=171/10^6.
$$
Indeed $3\sqrt{416/8}/126976\le\kappa$. The raw moment proof works with the exact real trace divided by eight, since its edge estimate uses only an upper bound on that number. For any chosen energy budget $u_*$ put
$$
 h_0\ge (186u_*+37531648)/126976,\qquad
 d=\xi(U({\rm all})-u_*)_+,\qquad \xi=1465/10^6.
$$
On a pass the [integer high-digit inequality](../upper/argument.md#replacing-two-high-cells) bounds high energy by $h_0+3Z/126976+d$. The shift $d$ is fixed at the prefix and must be included in the opening correction.

## Three sets in the physical layout

Use the [assembly](../moving/history.hpp#L175) and the [actual packing](../law/prefix.hpp#L32). The [index check](cell_moments.py) enumerates all 512 pairs.

| Set | Half-open physical range | Contents |
|---|---|---|
| $F$ | $[0,15808)$ | 24 response cells, eight per plane, and six or seven partial-opening cells |
| $B$ | $[15808,29696)$ | 27 or 28 cells from $T_1$ rows 0 through 108 |
| $C$ | $[29696,30720)$ | Both cells in block 29, including the end of $T_1$ |

For $C$ use the [suffix intervals](../row4/rank.md#what-the-row-reads). A general cell costs $224\cdot64=14336$, a binary cell costs 224, padding costs zero. The resulting pair caps $224,14336,14560,28672$ occur 80, 104, 304 and 24 times respectively. Thus $\kappa R(C)\le8\kappa\cdot28672$ everywhere. Its eighth norm over uniform pair positions is at most 27, also on any earlier subevent. No assumption about row 109 or the binary products is required.

## Uniform images in small groups

For the [narrow classes](../rotloss/rows.md), the 24 selected cells in $B$ have the following local comparisons. Periodic inputs use two groups of 12. Repeated bands and two types use four groups of five and one of four. In the latter case take the fourteen early rows in order in runs of three with the last run of two. Each run uses distinct templates. Attach two distinct late rows to each run. A fixed translation on one template preserves uniformity inside its group.

The [nonconstant calculation](periodic.md#products-needed-by-a-moment) instead uses groups of 10, 10 and 4. For the entire periodic family use seven groups of two early rows plus two groups of four and one of two late rows. None of these partitions asserts joint uniformity across groups.

The remaining at most four cells in $B$ use single-row comparisons. Given $T_0$ and the fixed L0 coins, every $S_1$ row through 108 is fixed by the response, openings and $T_0$. The first 256 setup entries are jointly uniform at that stage by repair on the later columns. A zero row costs zero. Any nonzero row has a unit entry by shortness. Consequently its product is uniform, before restricting by the other observations.

Inside a group of $m$ cells there are $128m$ independent field words, each supplying one balanced radix-16 digit. Replace them by full uniform digit strings at density cost at most $q/(q-99\cdot128m)$ from [the balanced grid](../slices/collisions.md#from-uniform-rows-to-a-fourth-moment). Each nonnegative eighth power pays its own cost once. The exact one-cell distribution of $U$ is that of 32 singleton digit squares and 96 doubled squares. [Integer convolution](../reference/prices.py) gives $\|(U-6000)_+\|_8\le175$ including density and selection. Therefore
$$
 \left\|\xi(U(B)-28\cdot6000)_+\right\|_8\le 8
$$
by summing the positive excesses. The cells need no joint law for this step.

## An upper comparison for the spectrum

On the independent grid we need an upper bound on $\mathbb E R^8$ for a group. This is a convex function of the stacked physical inputs. Indeed $R^8$ is the sixteenth power of a norm, obtained by taking the Euclidean norm at each frequency and the fourth norm over frequencies.

Center one logical digit by adding $1/2$. Adding an independent uniform variable on $[-1/2,1/2]$ yields the uniform law on $[-8,8]$ and can only increase a convex expectation. This uniform law is below a centered normal of variance $176/7$ in convex order. For the absolute values the half-normal density decreases, starts above $1/8$ and has mass beyond eight. On $[0,8]$ its distribution function minus the uniform distribution function is concave, starts at zero and ends negative. Hence the difference changes sign at most once in the interior, from positive to negative. The difference of the two expected positive parts above a threshold has that difference as derivative. Its minimum on nonnegative thresholds is at zero or at infinity. At zero the normal absolute mean is $\sqrt{352/(7\pi)}>4$ since $\pi<22/7$. Symmetry and equality of means then give the convex comparison by the positive-part criterion.

Apply this comparison one logical coordinate at a time and restore the mean $-1/2$. The packing rows are orthogonal with squared lengths one or two. Add independent centered Gaussian noise to the smaller variances, again by convexity. We obtain isotropic variance $v=352/7$ in each physical coordinate. The mean vector retains squared length $56m$ by the packing identity. This comparison is one-sided and applies only after the local uniform projection.

Use the real orthonormal Fourier basis for the 64 conjugate pairs. In group $i$ of real and imaginary coordinates put $Z_i$ equal to the squared length of its $2m$ real Gaussian coordinates divided by $2v$, and let $\lambda_i$ be the same quantity for their means. Then
$$
 R^2=(16v)^2\sum_{i=1}^{64}Z_i^2,\qquad
 \sum_i\lambda_i=56m/(2v).
$$
The $Z_i$ are independent in this comparison. Each conjugate pair has $B=128vZ_i$. Completing the square gives the moment generating function $(1-t)^{-m}\exp(\lambda_i t/(1-t))$ for $t<1$. Thus
$$
 P_m(x,\lambda)=\sum_{k=0}^4 x^k\frac{(2k)!}{k!}
 \sum_{j=0}^{2k}\binom{m+2k-1}{2k-j}\frac{\lambda^j}{j!}
$$
is the formal series through degree four for moments of $Z_i^2$. Only polynomial operations modulo $x^5$ are needed.

For each $m$ below, [the rational check](cell_moments.py) verifies that every coefficient of $\log P_m$ through degree four in $x$ is a polynomial in $\lambda$ with nonnegative ordinary coefficients. The coefficient of $x^k$ has degree at most $2k$. The check recovers the polynomial by forward differences at zero through eight, expands the binomial basis into powers and tests each coefficient. Consequently $\sum_i\lambda_i^j\le(\sum_i\lambda_i)^j$ for $j\ge1$ allows concentrating all the mean on one frequency. The constant terms stay unchanged. Exponentiating in the truncated series preserves this coefficientwise bound. Put $\lambda=56m/(2v)$. The resulting eighth moment ceiling is
$$
 \frac{251}{250}\frac{q}{q-99\cdot128m}
 (16v)^8\,24[x^4]P_m(x,\lambda)P_m(x,0)^{63}.
$$

| $m$ | 1 | 2 | 4 | 5 | 10 | 12 |
|---|---:|---:|---:|---:|---:|---:|
| Upper eighth norm of $R$ | 9,735 | 16,390 | 29,500 | 36,030 | 68,650 | 81,700 |

[The checks](cell_moments.log) include both density factors. The norm triangle inequality over each partition gives $\|R(B)\|_8\le212560$ for the narrow classes, 205,740 for nonconstant columns and 229,060 for the full periodic class. Thus the first two can charge 37 for the scaled norm. The last can charge 40.

## The earlier response and opening digits

For the bound without a remaining event we can control $F$ without any independence of its rows. At L1 fix $S_1$ and the supports, then average over the signs. A scalar response $z$ is a sum of at most $110\cdot31$ signs with integer multipliers of magnitude at most four. Write $x,y,h$ for its balanced low, middle and high digits. Extend the two lower digits by reduction on every proposal.

* For $x$, retain one nonzero sign or take zero if none exists. Over the two choices the mean of $|x|^{16}$ is at most $(8^{16}+6^{16})/2$ by [finite enumeration](cell_moments.py).
* For $y$, the inequality $(|y|/8)^{16}\le .001+.51(1-\cos(\pi z/128))$ holds everywhere. When $|y|\le5$ the constant suffices. For six and seven the cosine is nonpositive. At eight the argument is within $\pi/16$ of an odd multiple of $\pi$. Its expectation as a cosine is nonnegative since each sign multiplier gives a nonnegative cosine factor. This yields a normalized sixteenth moment at most .511.
* For $h$ use $126976 h^2\le3z^2+83776$ on a pass. The [sign moment recursion](../upper/argument.md) gives $\mathbb E z^{16}\le2027025\cdot54560^8$ since $54560=110\cdot31\cdot16$. Transfer only the random square and bound the constant directly.

After selection the eighth norms of $x^2,y^2,h^2$ on the passing set are at most 59, 59 and 9 respectively. Each physical cell sums the logical squares with weight mass 224. Including the worst case for seven opening cells,
$$
 \|U(F)\|_8\le 224(16\cdot59+8\cdot9)+7\cdot14336=327936 .
$$
Take $u_*=25\cdot14336+28\cdot6000$. The 25 covers sixteen lower planes, seven openings and the two suffix cells. What may exceed the budget is the high plane and the positive image excess. Their combined scaled norm gives $\|d\|_8\le31$. With $R(F)\le8U(F)$, the suffix cap and the group estimates, $\|a\|_8\le525$ for the first two classes and 528 for the full periodic class. These bounds apply separately to each pair. The high center 1,070 suffices.

## A smaller remaining event

For the narrow classes use a different budget $u_*=135000+2\cdot14336+28\cdot6000$ and high center 785. Define
$$
 P_r=\kappa R(F_r)+\xi(U(F_r)-135000)_+,\qquad
 P=\left(512^{-1}\sum_{r=0}^{511}P_r^8\right)^{1/8}.
$$
This depends only on the L1 responses and partial openings. It has no $T_1$ or block 29 input. It can still depend on setup through earlier folds. For a threshold $r_0$ restrict to $P\le r_0$ before the L2 search. With norms now over the earlier submeasure **and a uniform column**, the position map $171(j-2)\bmod512$ is a permutation. Hence
$$
 \|d\|_8\le r_0+8,\qquad
 \|a+d\|_8\le r_0+72,\qquad
 \|a+d/2\|_8\le r_0+68.
$$
The last two use $37+27$ for the image and suffix contribution. The same three bounds hold without this restriction if $\mathbb E[1_I P^8]\le r_0^8$. The [price calculation](prices.md) averages the column coefficients with these norms.
