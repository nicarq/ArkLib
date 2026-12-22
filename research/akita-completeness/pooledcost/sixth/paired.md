# Four shifts that read the same packed digits

Use [the retained projection](../basis/projections.md) and [four low cells](../basis/cells.md) on the original ideal tape. The [price calculation](README.md) needs a different middle estimate on each channel. It uses a triangle inequality between the channels. Within one channel the sign averaging below is always on **all** 30 raw masks with their actual colex supports.

## Which observations are used together

Fix the channel and keep its middle deviation $Y_i$ centered at 4816 as in [the centered pairs](../../fiveactive/moments.md#the-two-centered-pairs). Take powers of $2Y_i$ up to six. At each site first combine repeated powers, then expand the power of the scalar centered digit on its 128-point grid. There are m distinct sites with nonconstant frequency, $0\le m\le6$. At each one use the Fourier label with its sign. Keep the common parity shift. Use [the colex comparison](../../middlecost/middle.md#expanding-the-carried-digit-without-a-frequency-cutoff) on the absolute character after conditioning on supports and averaging the signs. Its block factors are
$$
 F_b=\prod_{a=0}^{127}\exp\{(\rho_a/4)(\cos(2\pi v_{ba}/128)-1)\},
$$
with $v_{ba}$ the signed sum of the m labelled inputs at shift a, including the wrap signs. The weight $\rho_a$ is .245 on the first 121 positions, .190 on the next five and zero on the last two.

Take an integer moment order s with $ms\le64$ and $m>0$. Keep the following factors, bounding all others by one.

* L is the product over blocks 24–28. These supply five late T1 windows.
* $E_1,\ldots,E_n$ are the n individually available early T1 windows. The count is fixed by M as specified in [the placement argument](README.md#choosing-the-early-rows). It can be zero.
* G is the product on the four blocks among 0–11 using low L1 residues on this channel.

For $n>0$ bound the powered product by
$$
 (LG)^s\prod_j E_j^s\le \frac1n\sum_j(LG)^s E_j^{ns}.
$$
For zero use $(LG)^s$. For each summand first average $G^s$ on the L1 masks with the setup fixed. The product is between zero and one. The [joint comparison](../basis/cells.md) gives the full digit-grid mean plus a nonnegative error depending on $T_0$ whose mean is at most $2^{-153}$ before selection. The other factors involve no L1 masks. Given $T_0$ and the earlier coins we have the projection for L with the one chosen E. Use that projection while holding the error fixed. Drop the projection's good indicator only afterwards. The native windows enlarge to full digit grids at cost at most $(2^{32}/q)^{6\cdot128}$. Together with the earlier transfer the density fits $\tau=201/200$. An upper bound $2^{-134}$ on the error inside this density will suffice.

For the carried middle deviation of the **high** pair use its own channel in this calculation with $n=0$. The five late and four low projections are still available. No coupling between the two planes' reference grids is used.

## Grouping shifts on the independent grid

First suppose all m sites have different locations modulo 32. Work on one block with exponent s. The same proof with ns in place of s will treat an early block.

Normalize the shift weights by .245. Reduce the last five positive weights to $3/5$, leaving the first 121 equal to one. This increases the product. The resulting weights are the average indicators of subsets obtained by omitting the last two shifts and any two of the five preceding shifts. The weighted geometric mean is bounded by the maximum of the resulting estimates after integration, by Hölder. Thus work with one such subset. The four missing shifts occupy four different residue classes modulo 32.

Group the 128 shifts into 32 sets of the form $a+32\{0,1,2,3\}$. In [the pairing map](../../middlecost/middle.md#the-32-residue-classes) the physical index $16g+u$ has partner $16(-g\bmod8)+u$. They have the same residue modulo 32. Consequently, in a group each site reads just one quartet of physical positions and its associated logical digits. Distinct sites use disjoint quartets within the group. For one site the 32 groups partition its inputs, so each independent digit enters at most m groups. Apply the independent-coordinate Hölder inequality with exponent m to the group factors. This inequality follows by integrating one independent digit at a time, applying ordinary Hölder to the at most m factors depending on that digit, padding by ones. After each integration the affected factors are their m-norms in the eliminated variables.

For a retained shift the powered kernel is now
$$
 f(v)=\exp\{(.245ms/4)(\cos(2\pi v/128)-1)\}.
$$
Write $u_j$ for its nonnegative Fourier weights, summing to one. Nonnegativity follows by expanding the exponential in powers of the cosine. Assign independent auxiliary frequencies with law u to the retained shifts in the group and zero to the others. For a uniform logical digit D on $[-8,7]$ put $\psi(x)=|\mathbb E\exp(2\pi\mathrm i xD/128)|$. Integrate the digit characters and take absolute values. The product splits across sites for fixed frequencies. Apply Hölder with exponent m on this frequency space to the site contributions. This step uses the same frequency vector for all sites.

For a fixed label k a singleton reads one digit. The two members of a packed pair read the sum and difference of the same two digits up to signs and interchange. Negacyclic signs can only exchange or negate the arguments. Distinct pairs and singletons for this label use disjoint frequencies and digits. Thus their factors after the second powering, before taking roots, are
$$
 \begin{aligned}
 A_k&=\sum_j u_j\psi(jk)^m &&\text{one retained singleton},\\
 B_k&=\sum_j u_j\psi(jk)^{2m} &&\text{one member of a pair retained},\\
 P_k&=\sum_{i,j}u_i u_j
              [\psi((i+j)k)\psi((i-j)k)]^m &&\text{both members retained}.
 \end{aligned}
$$
There are 32 singleton positions and 48 pairs across the 32 groups for each label. The four omissions cannot hit the same pair twice. If r omissions hit singletons, the counts are $32-r,4-r,44+r$ in the order above. The contribution of one label in the s-norm is therefore at most
$$
 \max_{0\le r\le4}
       (A_k^{32-r} B_k^{4-r} P_k^{44+r})^{1/(m^2s)}. \tag{1}
$$
The exponent accounts for both applications of Hölder and the initial s-norm. Multiply five copies for L, four for G, and n copies evaluated at ns for the one early block raised to the higher power. A separate maximizing r for each site only increases the bound.

If two locations agree modulo 32, use the [individual shift calculation](../../middlecost/middle.md#the-32-residue-classes) on the **whole monomial**, with read count $2m$. Its matched-pair estimate also allows different labels in each pair. For j nonconstant sites in the residue class use `book.phase(m,m,1,s,blocks,False,j)` with the same three block counts and the same change to ns for the early term.

In either case let $b_l$ be the resulting four-block factor for site l of G. To absorb the common low comparison error use
$$
 \prod_l b_l^s+2^{-134}\le\prod_l (b_l^{ms}+2^{-134})^{1/m}
$$
by Hölder on two points. This is `include_bias` in [the single-side calculation](../../sparsecost/single_side.py). Multiply the revised G factors with L and E. These bounds are on norms over earlier data of a nonnegative envelope of a mask mean.

## Signed coefficients and the low pair

For $z=2t+p$, $p\in\{0,1\}$, the scalar carried deviation is independent of p. Its powers are symmetric under $t\mapsto -1-t$. In the basis $\exp(\pi\mathrm i k(2t+1)/128)$ the coefficients are real. [shifts.py](shifts.py) checks nonnegative constant terms through degree six and strictly negative coefficients at 1 and 3 at every positive degree by directed cosine intervals. Delete the following monomials only in the distinct-residue part.

* For one nonconstant location delete frequencies $\pm1,\pm3$.
* For three nonconstant locations delete the terms with each frequency $\pm1$.

Indeed each deleted coefficient product is nonpositive. Conditional on the supports, parity is fixed since changing a sign changes the integer response by an even number. The parity shift has positive real part since the sum of absolute frequencies is at most three. All sign factors are cosines with arguments of magnitude at most $3\cdot16\pi/128$. Their product is nonnegative. The deleted contribution to the real mask mean is thus nonpositive at **each prefix**. This argument would not justify these deletions with any subset of the signs held fixed.

Use the [coefficient product](../../middlecost/middle.md#recombining-moments-and-prices) for one channel through degree six. Eight residue classes have weight one and 24 have weight two. Multiply the degree i coefficient by $2^i i!$. Compute the individual shift sum for all classes, subtract its part with at most one nonconstant per class, add that part using (1), then subtract its signed deletions. In both subtractions round the subtracted sum down on the **same upper factor grid**. In particular the subtracted grid value need not bound a physical coefficient below. `kernel` returns $K_{m,i}(s)$ for the remaining nonnegative comparison.

On every prefix event of mass p, padded by zeros when needed, an upper bound on the mean of the nonnegative envelope for the signed raw moment of $2Y_i$ of degree d is
$$
 y_d=K_{0,d}+\sum_{m=1}^d\min_{s\,:\,ms\le64}(\tau/p)^{1/s}K_{m,d}(s).
$$
Use the listed [orders](../../jointcost/pair.py) and order one. The minimization follows by Hölder separately for each m. The zero-degree entry is one.

For the true centered low pair X take the moments $x_k$ of two independent reference cells on the full digit grid. They are nonnegative through degree six, as checked in `low_terms`. Use [the arbitrary common-phase estimate](../../middlepartial/moments.md#low-projection-with-an-arbitrary-middle-phase) with two late blocks, degree zero in the additional mask polynomial, and coefficient $P_k$ from [low_projection.py](../../middlepartial/low_projection.py). The [placement](../basis/projections.md#where-the-projection-is-used) gives the required comparison for any nonconstant low side, freezing the opposite low and middle observations on those blocks. Use the triangle inequality on the full mixed character expansion. Each middle factor costs at most 56000, since the total doubled weight is 448 and both parity lifts are included. Use no sign deletion in that error. The constant low coefficient leaves the original signed middle comparison. Thus the same type of nonnegative upper envelope for the signed moment of $X+2Y_i$ has event mean bounded by
$$
 r_d=\sum_{k=0}^d\binom dk x_k y_{d-k}
          +(\tau/p)^{1/2}\sum_{k=1}^d\binom dk P_k 56000^{d-k}.
$$
The second sum uses the second norm of the common-phase error. The low-only estimate $\ell_d$ uses $x_d$ plus the same error, which is conservative. These estimates apply on real prefix events with arbitrary correlations among the retained quantities. They make no assertion of independence of the physical low and middle response energies.
