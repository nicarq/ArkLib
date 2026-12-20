# Joint L3 price when the tail preserves both ranks

Use [the ideal shared setup](../historymass/README.md#experiment) with the [73,231-byte plan](../refs/schedule-catalog.tsv#L94). Fix an admitted root and ordinary query before drawing any coins. For the root digit matrix of 1,024 rows, let $r_+,r_-$ be its ranks in the two large fields. Suppose

* restricting the matrix to columns 1,408 through 2,559 preserves each rank, and
* $2048-r_+-r_-\le47$.

For these inputs,
$$
 \boxed{\Pr[H_3]\le 0.003704842+\mathbb E[1_{R_2}D].}
$$
Thus **295,158 parts per billion** remain for the full [original response](../residualrank/response.md) under the 0.004 diagnostic. The [mixed comparison](../mixedcost/guard.md) at five slots and 80% credit leaves 293,263 for its smaller residual. Both statements use the actual pooled pass, cap and credit. This result alone does not bound the residual.

## The same 300 outputs

Use [the group comparisons](comparison.md) with [the extension at block 15](opening.md). Work on their common retained measure with lost probability below $2^{-59}$ including early selection. This measure can have fractional weights. The first 29 groups each have ten images. Each of the final ten groups has one. The group laws replace the earlier miss and excess tests in this calculation. They give no information about whether each older test passed.

For a nonzero source, a group of $k$ images has a uniform comparison on $128k$ words before selection. Use this for each nonnegative function of that group on its own earlier fibers, omitting unrelated constraints. Also discard cases of a zero half of a uniform output, as in [the centered price argument](../signed/credit.md#a-price-covering-every-assignment), at cost below $600(251/250)q^{-64}<2^{-2000}$. Reduce a structural zero group to zero centered deviation when forming upper bounds. The whole group is zero in that case. All the comparisons are made before the raw L2 proposal and no new rejection condition is imposed.

Use $S,\alpha,\beta_0,\gamma,g,M,V,u,D$ as in [the original definition](../residualrank/response.md). In particular $\beta=\gamma\beta_0$. Write $x_D$ for the normalized sum of centered prices in the multiplier of D. It satisfies $\alpha(V-M)/g\le x_D$. The [24th moment comparison](../signed/credit.md#moments-and-quantiles) applies to exactly these group sizes. It uses the centered quartic or its two half prices on every possible assignment of physical rows. On structural zero groups the upper centered sum can be taken to be zero. Only an upper bound on the **positive part** is needed, so the triangle estimate uses zero for the absolute group term there. The [calculated norm](reserve.log) is at most $0.216700$. Charge $x_D>0.79$ at probability at most $(216700/790000)^{24}$.

## Converting the original multiplier

For a physical group $b$, let $Q_b$ be the sum of the original individual image-cell prices $p_i(e)$ in that group, and $\mu_b$ its mean on the independent balanced digit grid. On a structural zero use $Q_b=\mu_b$, which only increases the upper comparison. The total $\sum_b Q_b$ bounds V. Let
$$
 \mu=\sum_b\mu_b,\quad g_0=S-\alpha\mu,\quad
 x=\alpha(V-\mu)/g_0,\qquad
 p_0=\beta\mu/g_0,\quad c_0=\beta S/(\alpha g_0).
$$
The exact $\mu$ rounds up to 509,242,679,597. This differs from the sum of the individually rounded means. We have $g_0\ge g$ and $2p_0>c_0>0$. At $x_D\le0.79$,
$$
 S-\alpha V=g_0(1-x)\ge g(1-x_D)\ge0.21g\ge g_0/5 .
$$
Hence $x\le4/5$. The change of center needs this small reduction of the original threshold.

At a reached prefix set $a=\alpha V/S$. The [chord and first-passing comparison](../signed/README.md#two-charges-and-their-denominators) bounds the conditional joint probability of proceeding and exhausting L3 by
$$
 a^{4096}+\frac{\gamma\mathbb E_{\rm raw}P}{S-\alpha V}
 \ \le\ (1-g_0/(5S))^{4096}
       + p_0+c_0\frac{x}{1-x}+ D .
$$
Indeed the middle numerator is at most $\beta V+u$, and $u/(S-\alpha V)\le u/[g(1-x_D)]=D$. The retry term is below $2^{-490}$. Drop the prefix restrictions on the nonnegative response charge only after this comparison.

## A convex price for each group

Define $f(y)=y+y^2+y^3+y^4+y^5+5y^6$. It is convex on the whole line. Its second derivative is
$$
    2+6y+6y^2+y^2(6+20y+150y^2)\ge0 .
$$
For $x\le4/5$ and $x\le y$ we have $x/(1-x)\le f(y)$. Up to $4/5$ this follows by summing the geometric series with remainder. Above it, $f(y)\ge f(4/5)=4$. Also $f(y)\ge-1/2$, by the same bound with $x=-1$ for $y\ge-1$, and by pairing consecutive powers for $y<-1$.

Choose positive weights $\lambda_b$ summing to one before the experiment. Set $y_b=\alpha(Q_b-\mu_b)/(g_0\lambda_b)$. The inequality $x\le\sum_b\lambda_b y_b$ and Jensen give
$$
 p_0+c_0\frac{x}{1-x}\le
     \sum_b\lambda_b\left(p_0+c_0 f(y_b)\right).
$$
Each summand is nonnegative even beyond the guarded range. [The four Lean lemmas](Reserve.lean) prove convexity, the rational comparison, nonnegativity and the finite grouping inequality. The proof does not replace the distribution of the sum by a product law.

Apply the group law separately to each summand. Enlarge its at most 1,280 words to complete eight-digit strings on $[-8,7]$. With the [early transfer](../residualrank/response.md#integrating-the-test) this costs at most
$$
       1.003291(2^{32}/q)^{1280}<1.003321.
$$
A structural zero contributes $p_0$ inside the parentheses. By Jensen the grid mean is at least this large, since the grid mean of $y_b$ is zero. Therefore after averaging the local branches we pay the same grid upper bound once per group.

## Replay

Use weights proportional to $1+\lfloor\sqrt{\lceil\operatorname{Var}_{\rm grid}Q_b\rceil}\rfloor$. The [direct computation](reserve.py) expands moments through order six with exact fractions. The sum of the unnormalized weights is 21,115,484,786. With the density factor the group price is below $3704841825849\cdot 10^{-15}$. All four exceptions and retry allowances together cost less than $34\cdot10^{-15}$. The [second computation](reserve_control.py) independently places all 2,400 cells, convolves their digit law and uses cumulants to check every group. It rejects an unadjusted threshold of $4/5$ for the original center.

Run `bash check.sh` with Python, NumPy and Lean 4.36.0 with Mathlib. The replay covers [both comparison scripts](comparison.md#cost-and-verification), the [extra block 15 checks](opening.md#total-and-replay), the [reference calculation](reserve.log), [independent computation](reserve_control.log) and [four axiom reports](reserve_axioms.log). The passage from the sampler to these finite inequalities is a written proof.
