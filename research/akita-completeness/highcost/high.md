# Removing the two high cells from the original pooled response

For any fixed admitted root and ordinary query, the original expectation $\mathbb E[1_{R_2}D]$ is at most the residual defined below plus **419 ppb**. The residual uses neither high digit and keeps one fifth of the original $\beta_0 V$. Removing an opening at every column where its four-coordinate projection succeeds raises this fee to **440 ppb**. The residual still needs a bound. The calculation gives no probability for the event that all reduced prices lie within their guards.

This is the ideal shared-tape law of [the pooled response](../residualrank/response.md) on the corrected 73,231-byte direct fp32 schedule. It uses one prospective L2 mask set with its one fresh opening point. Repeated addresses and the dependence among all the response columns stay in place. This is a written proof with arithmetic checks.

## Exact replacement

Use $S,\gamma,g,\beta_0,\alpha,x,t,V,W_j,C,P,D$ of [the pooled response](../residualrank/response.md). In band $i=0,1,2,3$ the column counts are $(80,160,32,240)$ and the image cell counts $m_i$ are $(5,4,5,5)$. Write $s_j$ for the actual sum of the $m_i$ image energies. Set
$$
 b_i=4816\,1_{j<240}+224\,1_{80\le j<272},\qquad c_i=19264+b_i.
$$
Replace the binary energy by the indicated 224 bound **before** using any point comparison, including when it depends on the point. This is precisely the cap in [the shared point comparison](../pointcost/all_openings.md). The actual image allowance is unchanged. It satisfies
$$
 W_j\ge m_i(p_i(e)-1),\qquad e=\lfloor s_j/m_i\rfloor
$$
by convexity before upward rounding in directl3/images.py. The inequality holds for either entry in the minimum defining $W_j$.

Write $L_j,M_j,H_j$ for the low, carried middle and high pair energies. Write $U_j$ for the opening energy, zero if absent. Let $l_j$ and $o_j$ be zero or one, chosen before the L2 proposal. A one removes that term, subject to the projection or low test below. Set
$$
 T_j=H_j+l_j(L_j-9632)+o_j(U_j-4816),\qquad
 B_j=(1-l_j)L_j+9632l_j+M_j+(1-o_j)U_j+4816o_j+224\,1_{80\le j<272}.
$$
Always take $o_j=0$ when $j\ge240$. Thus the column energy is at most $s_j+B_j+T_j$.

At integer $k$, let $w_i(k)$ be the maximum over $0\le e\le14336$ of
$$
 \left(\frac{C(c_i+m_i(e+1)-1+k)}{m_i(p_i(e)-1)}-\alpha\right)_+ .
$$
Extend $C$ constantly on either side of its table. For $k\le0$ this maximum is zero. The first positive $k$ are respectively 3322, 3650, 3174 and 3173. Choose a guard increment $\Delta$ from a line of the table. Replace the price by
$$
 C_j^\circ=\max_{-9632l_j-4816o_j\le v\le28672+19040l_j+9520o_j,\ v\in\mathbb Z}
 \{C(s_j+B_j+v)-W_j w_i(v+\Delta)\}.
$$
This no longer uses the high energy or any other removed term. It obeys
$$
 B_j\le c_i+\Delta \quad\Longrightarrow\quad C_j^\circ\le\alpha W_j.
$$
On all other draws keep the full new price. Its error at the actual removed energy is bounded by $W_jw_i(T_j+\Delta)$.

Use $C_j^\circ$ in the original pooled $P$, keeping its positive part over the sum, cap, pass indicator and disabled branch. Call the result $P^\circ$. In $D$ use this $P^\circ$ and $(1-\theta)\beta_0V$ for the credit. Denote the result by $D^\circ$. This is an analytic comparison only. No change to the actual prover or to the selection rule is needed. For the stated lines,
$$
 \mathbb E[1_{R_2}D]\le \mathbb E[1_{R_2}D^\circ]+\delta\,10^{-9}.
$$

| Source condition | Removed | $\Delta$ | $\theta$ | $\delta$ in ppb |
|---|---|---:|---:|---:|
| Any | High | 0 | .6 | 10,036 |
| Any | High | 0 | .8 | 419 |
| Any | High | 100 | .8 | 2,819 |
| Any | High | 200 | .8 | 19,923 |
| Any | High and projected opening | 0 | .8 | 440 |
| Any | High and projected opening | 100 | .8 | 2,977 |
| Sparse as below | High | 1400 | .1 | 1 |
| Sparse as below | High and protected low | 0 | .8 | 1 |
| Sparse as below | High and protected low | 50 | .8 | 30 |
| Sparse as below | High, protected low and projected opening | −100 | .9 | 25 |
| Sparse as below | High, protected low and projected opening | 0 | 1 | 1 |
| Sparse as below | Same with sharper lower moments | 0 | .8 | 7 |
| Sparse as below | Same with sharper lower moments | 50 | .8 | 46 |
| Sparse as below | Same with sharper lower moments | 150 | .9 | 67 |

Any subset of the indicated low cells by column or projected openings may be removed. For the low test require both channels of the pair to meet the T1 or $h\ge8$ branch of [the low-digit comparison](../lowcost/low_charge.md), or be structurally zero. The choice on a channel between the two nonzero branches follows that note. A zero channel's negative deviation may be replaced by zero. For the opening test use the [realized rank test](../pointcost/projected_slots.md) at the prefix, before observing the prospective point. More generally the stated conditional moment bounds with $n\le157353$ suffice. Failure leaves the opening in $B_j$, hence no rank failure probability is implicit here.

The sparse rows use at most 11 unrestricted cells, five earlier high cells and six T1 cells in each pair, with at most 12 possibly occupied S1 rows per L1 column. For example, the fixed root with column zero as its only active column and active rows $11,58,104,151,197,244,337,663$ satisfies this and protects **all** the lows. The first four indicated rows by themselves suffice too. The row count is a specific example, not a claim for all placements of eight active rows. The high-only lines apply even with no protected lows. If the true source has no projection or protection in a column leave the related energy in its price.

## The high center and its conditional fourth moment

At physical column $j$ let $r=171(j-2)\bmod512$. Use the 60 packed inputs at indices $r+512k$ for $0\le k<60$. Denote their total energy by $U$ and their spectral quantity in pairenergy/spectrum.md by $R$. In detail, for each odd 256th root $z$ put $B(z)=\sum_x |x(z)|^2$ over these inputs. Then $R=(128^{-1}\sum_z B(z)^2)^{1/2}$ and $U=128^{-1}\sum_z B(z)$. Both are subadditive over disjoint groups of cells by the norm triangle inequality.

Set
$$
 h=296+(1465/10^6)U,\qquad a=(171/10^6)R.
$$
The trace bound in pairenergy/spectrum.md and the scalar inequality $126976d_{\rm high}^2\le3z_{\rm raw}^2+83776$ in upper/argument.md give $H_j\le h+Z$ on a pass. Here $Z$ is the weighted raw sign quadratic form minus its trace given supports, scaled by $3/126976$. The actual colex inclusion argument of powers/argument.md gives at the prefix
$$
 \mathbb E_m Z=0,\qquad \mathbb E_m Z^2\le a^2,\qquad \mathbb E_m Z^4\le16a^4.
$$
The expectation averages one set of raw masks. It uses no pass conditioning. The point is independent of that set at the prefix.

### A cap on one packed cell

For any legal 128-digit vector, $U\le14336$ and $R\le103000$. To see the latter, expand the packing of law/prefix.hpp at a fixed $z$. Its logical basis vectors evaluate to 32 singleton monomials and both sums and differences at the 48 paired positions. At each of the 256 phases spaced by $\pi/256$, project these evaluations onto the corresponding real line. The sum of absolute projections times eight bounds that projection of the output. One of the lines makes angle at most $\pi/512$ modulo sign. The directed cosine intervals of residue/verify.py and $1-(22/7)^2/(2\cdot512^2)$ as a lower bound for its cosine give $|x(z)|^2\le817667$ at all 64 conjugate representatives. These 64 squares sum to at most $64\cdot14336$. Filling one up to 817667 and putting the remainder in a second maximizes the sum of squares, since the cap exceeds half that total. Dividing by 64 gives $R^2\le103000^2$. This also gives the deterministic total bounds $296\le h\le1557$ and $a\le1057$.

### Bounds on any reached event

Restrict to the good local half events of shifts/argument.md for T1 rows 0 through 108. Their joint exception on the reached law is at most $(251/250)218\cdot2^{-289}$. For any restricted event $E$ of mass $p>0$ at the reached prefix we bound the conditional averages of $U$ and $R$. The test for $E$ can depend on the entire prefix. It is removed by Hölder before each marginal comparison. In particular for every $s\ge1$ a nonnegative quantity $X$ with reached moment at most $m_s$ has event average at most $(m_s/p)^{1/s}$. Different moments and source terms may use different exponents.

Partition the 60 inputs into up to $f$ unrestricted cells, $n_h$ high L1 cells in the first 12 blocks and $n_t$ T1 cells from indices 15808 through 29695. Omit only structural zeros. The universal choices are $f=25,n_h=8,n_t=28$. They count one extra possible cell across the alternative layouts. Use the actual 60 cells in the deterministic cap for $h$. For structural tests use moving/history.hpp with the six L0 response digits corrected to radix eight as in reference/model.py. Mark S1 positions $6c+d$ for each active column and $0\le d<6$, positions $15360+\lfloor(11r+d)/8\rfloor$ and $16768+11r+d$ for each active row and $0\le d<11$, and the full nonlinear suffix in row 109, columns 128 through 194. An L1 response cell can vanish by position if its S1 column is unmarked. An E1 or T1 cell can vanish if its S1 row is unmarked. Keep the two cells from block 29 unconditionally. [The layout count](geometry.py) implements these upper counts. The long root example has maxima $(11,5,6)$ and at most nine marked slots in any L1 column. The four-row example has $(11,5,4)$ and at most five slots. The four straddling T0 groups activate all rows 65 through 72, which cover the 1024 low channels by T1.

For an earlier high cell, let $d$ be the bound on marked slots per L1 column, 110 in general. Before its L1 pass check each scalar has at most $31d$ independent sign multipliers of magnitude at most four conditional on the supports and input. The elementary sign moment recursion of upper/argument.md bounds its $2s$-th moment by $(2s-1)!!(31\cdot16d)^s$. After multiplying the nonnegative moment by the early first-pass factor $251/250$, using the high digit inequality and summing the 224 weights, the following bounds hold on $E$ for one such cell:
$$
 u_h(p)=224\min\left(64,\frac{83776+3\cdot31\cdot16d\,q(p)}{126976}\right),\quad
 q(p)=\min_{s}\left(\frac{(251/250)(2s-1)!!}{p}\right)^{1/s},\quad
 r_h(p)=\min(103000,8u_h(p)).
$$
Here and below take $s=4,6,\ldots,48$. The inequality $R\le8U$ follows by concentration on a single conjugate pair.

A live T1 cell uses one half's uniform comparison only. Any zero cell may be retained with zero charge. The combined transfer and digit density are at most $(251/250)(2^{32}/q_f)^{1024}\le201/200$ with $q_f=2^{32}-99$. On the independent uniform digit grid let $U_*$ be the one-cell energy with 32 ones and 96 twos as weights. Its moments are obtained from reference/prices.py. Hence
$$
 u_t(p)=\min\left(14336,\min_s \left(\frac{(201/200)\mathbb E U_*^s}{p}\right)^{1/s}\right).
$$
For the spectral moments use the Gaussian comparison of pairenergy/spectrum.md on one cell. It applies to $R^s$ for every such $s$, as a positive power of a norm of the input. The centered logical coordinates admit independent Gaussian upper comparisons in convex order after smoothing, and adding noise equalizes the physical variances to $\sigma=352/7$. The physical mean has squared length 56. In the orthogonal real frequency basis write $Z_i$ for the squared length of the pair divided by $2\sigma$, with noncentrality $\lambda_i$ on the same scale. Then $R^2=(16\sigma)^2\sum_i Z_i^2$, the $Z_i$ are independent on this comparison, and $\sum\lambda_i=56/(2\sigma)$.

For completeness the concentration of the noncentrality extends to every finite order. The cumulants of $Z_i$ are $(j-1)!+j!\lambda_i$ from its moment generating function $(1-t)^{-1}\exp(\lambda_i t/(1-t))$. The $k$-th cumulant of $Z_i^2$ is a sum of nonnegative products of these cumulants. Indeed expand the moment on $2k$ slots by set partitions, with two slots per square. Join slots in each square as well as slots in each partition block. Group the terms by the resulting connected components of the $k$ pairs. For any fixed component partition the sum factors over components. The defining moment-to-cumulant recursion then identifies the cumulant with the sum for one connected component. Thus the cumulants are polynomials with nonnegative coefficients in $\lambda_i$. Summing over $i$, use $\sum_i \lambda_i^j\le(\sum_i\lambda_i)^j$ for $j\ge1$, retaining the 64 constant terms. Reassembling the moment again uses nonnegative products. This justifies moving all the noncentrality to one pair for the upper bound.

Use the formal polynomial through degree 24
$$
 P(u,z)=\sum_{k=0}^{24}z^k\frac{(2k)!}{k!}
                       \sum_{j=0}^{2k}\binom{2k}{j}\frac{u^j}{j!}.
$$
The one-cell spectral bound is
$$
 r_t(p)=\min\left(103000,\min_s
 16\sigma\left(\frac{201}{200p}(s/2)![z^{s/2}]
 P(56/(2\sigma),z)P(0,z)^{63}\right)^{1/s}\right).
$$
These are finite moment identities. They do not require convergence of the formal generating series for $Z_i^2$.

Consequently for every event as above the average of $a$ is at most $a_p$ and the average of $h$ is at most $h_p$, where
$$
 a_p=\frac{171}{10^6}(103000f+n_h r_h(p)+n_t r_t(p)),\qquad
 h_p=\min\left(1557,\ 296+\frac{1465}{10^6}(14336f+n_h u_h(p)+n_t u_t(p))\right).
$$

## An event bound for the removed terms

All norms and expectations in this section without an event subscript are on the prospective masks and point **at a fixed prefix**. Set $O=U_j-4816$ when removing an opening and zero otherwise. By shortspan/openings.md, on the realized test,
$$
 |\mathbb E O|\le .001,\qquad \mathbb E O^2\le n=157353,\qquad \mathbb E O^4\le3n^2.
$$
In particular $|\mathbb E O^3|\le 2n\cdot397$ by Cauchy. For each low channel being removed, use $X_i$ in [the low-digit comparison](../lowcost/low_charge.md). On a structurally zero or retained channel set $X_i=0$. This may increase the removed contribution for a zero channel. Thus on every pass
$$
 T_j\le h+Y+O,\qquad Y=Z+X_1+X_2.
$$
The point, hence $O$, is independent of $Y$ given the prefix. The three summands of $Y$ need no independence.

Take the simple low bound first. Put $x_i=\|X_i\|_4$ and $A=a+(x_1+x_2)/2$. Then $\|Y\|_4\le 2A$ and $A\le11000$. On a prefix event of mass $p$ as before, the average of $A$ is at most
$$
 A_p=a_p+\min\left(9520,\left(74125360508+26000\sqrt{(251/250)/p}\right)^{1/4}\right).
$$
In the absence of low removal use $A_p=a_p$. Indeed, (1) of [the low-digit comparison](../lowcost/low_charge.md), then Cauchy and Jensen, bound each channel separately. The branch selection is as in that note. A choice to leave a tested term in place at some prefixes just drops a nonnegative error charge at those prefixes.

The following bounds have the common form
$$
 \frac{\mathbb E(Y+O)^4}{16}\le c(A)^4=(A^2+r)^2+D_*,\qquad r,D_*\ge0.
$$
* With no opening removed, use $r=D_*=0$.
* With only highs and an opening, $Y=Z$ has zero mean and $\mathbb E Y^2\le A^2$. Expansion gives at most $A^4+.001 A^3+(3/8)nA^2+3n^2/16$ on the left. Here $\mathbb E|Y|^3\le4A^3$ by Cauchy. Use $r=\lceil 3n/16+1\rceil$ and $D_*=\lceil3n^2/16\rceil-r^2$ since $.001A\le2$.
* With low removal too, the elementary expansion gives $A^4+.002 A^3+(3/2)nA^2+n\cdot397 A+3n^2/16$. Use $397A\le(2/5)A^2+(5/8)397^2$ and $.002 A\le22$. Thus $r=\lceil .96n\rceil$ and $D_*=0$ suffice.

### Using the lower moments of the low cells

For a sharper alternative to the last line, use $\lambda=.76,\eta=.002$, and, on tested nonzero channels,
$$
 x_i=\max\{522,\|X_i\|_4,\|X_i\|_2/\lambda, |\mathbb E X_i|/\eta\},\qquad
 A=a+(x_1+x_2)/2.
$$
Keep $x_i=0$ elsewhere. In (1) of [the low-digit comparison](../lowcost/low_charge.md) use the error before the last integer rounding of tailsingle.py. For orders one, two and four the upper bounds $b_1,b_2,b_4$ are $.00000021,.012,26000$ on both allowed branches, as checked by low_checks.py. The independent moments are $0,157352,74125360508$. The last two do not exceed $\lambda^2\cdot522^2,522^4$. Bound the maximum by 522 plus the sum of positive deviations above 522. Using the tangents of the fourth and second roots at $522^4$ and $\lambda^2\cdot522^2$, respectively, gives
$$
 A_p=a_p+\min\left(9520/\eta,522+.00018\sqrt{(251/250)/p}\right),
 \qquad b_1/\eta+b_2/(2\lambda^2\cdot522)+b_4/(4\cdot522^3)\le .00018.
$$
Here $\|Y\|_2\le 2\lambda A$, $|\mathbb E Y|\le2\eta A$ and $\|Y\|_4\le 2\min(11000,A)$. The last cap follows from the actual low range, even when $x_i$ is large. Expanding the independent opening correction now gives
$$
 \frac{\mathbb E(Y+O)^4}{16}\le
 A^4 +22A^2+\frac32\lambda^2 n A^2+\eta n\cdot397 A+\frac3{16}n^2.
$$
With $2\cdot397 A\le397^2+A^2$, use $r=\lceil .435n\rceil=68449$ and $D_*=0$. This is the sharper.py comparison. It does not clip either low cell.

## Pricing with secants

Let $F_j$ denote the conditional expectation of $w_i(T_j+\Delta)$ on prospective passes, with zero integrand on failures. It is enough to take the interval for $v$ in the replacement as large as if every eligible term were removed. Let $k_{\max}$ be its upper endpoint plus $\Delta$. Take $L=296$ and $K=\min(1557,296+\lceil(1465/10^6)(f+n_h+n_t)14336\rceil)$. For the high-only calculation in high.py use $K=1557$ even for sparse roots. Let $b$ be affine on $[L,K]$ with endpoint values positive and no larger than
$$
 b(t)\le\min_{k\le k_{\max},\ w_i(k)>0}
   \frac{k-\Delta-t}{2(w_i(k)/\beta_0)^{1/4}},\qquad t=L,K .
$$
Each constraint is affine in $t$, hence holds throughout. All numerators for the prices used are positive. At a positive price on a pass, use $k=T_j+\Delta$, then $k-\Delta-h\le Y+O$. Consequently
$$
 F_j\le\beta_0(c(A)/b(h))^4 .
$$
In the implementation the fourth root in the denominator rounds upward at $10^{-8}$, and the resulting endpoint rounds downward at $10^{-4}$.

For a given $p$ choose $q>0$ with $qb(K)\ge c(0)$. The inverse
$$
 g_*(z)=\sqrt{\sqrt{z^4-D_*}-r},\qquad z\ge c(0)
$$
is increasing and concave as the composition of $(z^4-D_*)^{1/4}$ followed by $\sqrt{z^2-r}$. Both increasing functions have nonincreasing derivative in the interior. Join the values of $g_*(qb(t))$ at $L,K$ by a secant $\ell(t)$, allowing both endpoint values to be rounded down while preserving their order. If $A_p\le\ell(h_p)$, then
$$
 \Pr(G\cap R_2\cap\{F_j>\beta_0 q^4\})\le p .
$$
Indeed, on this event $A>g_*(qb(h))\ge\ell(h)$. If it has mass at least $p$, take its conditional mean. The mean of $A$ is at most $A_p$ and that of the decreasing affine function $\ell(h)$ is at least $\ell(h_p)$, a contradiction. The event bounds above decrease with event mass. Here $G$ denotes the required good T1 events. For the high-only calculation one can directly take $q=a_p/b(h_p)$ and round $q^4$ upward to the next $10^{-10}$. The other calculations find an admissible $q$ on multiples of $10^{-5}$ by bisection, rounding $qb(t)$ and the inverse downward to multiples of $10^{-4}$ before interpolating.

## Restoring the original pooled expectation

At a good reached prefix the positive part and cap in $P$ are increasing and 1-Lipschitz. Thus the conditional mean of $P$ is at most that of $P^\circ$ plus $\sum_j W_jF_j$. The original multiplier gives
$$
 D-D^\circ\le \frac{5\gamma}{g}\sum_j \min\{S,W_j(F_j-\theta\beta_0)_+\}.
$$
For the inserted caps first use this inequality without them, then use $D\le 5\gamma S/g$ and $D^\circ\ge0$. In particular occasional huge values of the normalized penalty need no bound by one.

Use the decreasing grid $p_0,\ldots,p_N$ consisting of $j2^{-k}/16$ for $k=0,\ldots,59$, $j=16,15,\ldots,9$, followed by $p_N=2^{-60}$. For each band take $q_i(p)$ as above. In the decreasing rearrangement, integrate each term on $(p_{v+1},p_v]$ using the bound at the left endpoint. On the smallest interval of mass $p_N$ use $S$. With $W_j\le m_i p_i(14336)$, this gives the following ceiling in ppb, including the joint exception:
$$
 \delta=\left\lceil 10^9\frac{5\gamma}{g}
 \left[S\left(\frac{251}{250}218\cdot2^{-289}+512p_N\right)
 +\beta_0\sum_i N_i m_i p_i(14336)
 \sum_{v=0}^{N-1}(p_v-p_{v+1})(q_i(p_{v+1})^4-\theta)_+\right]\right\rceil.
$$
Here $N_i$ is the number of columns in band $i$. This argument needs no independence between columns or between a price and its image.

## Openings that remain

The [shared point comparison](../pointcost/all_openings.md) can still be applied to the unremoved openings. Freeze the prospective masks and drop any point-dependent stop. For each remaining opening bound its new price as a function of its energy by an increasing convex majorant on $[0,14336]$, using the already fixed binary cap 224 in the applicable bands. Keep the other new prices as constants. Apply the shared comparison to the pooled positive part, with one common scalar $224d_*^2$ of that note. Use the smaller of the resulting expectation and the original constant cap $S-\alpha V$, on enabled branches only. Do not condition on any actual opening or push this cap inside the comparison. The additional exception in the original expectation is at most $(5\gamma S/g)\cdot .204$ ppb for all 240 columns. For just the specified 24 columns use the smaller exception in that note. These extra fees are separate from the table above.

The unresolved quantity is the expectation of the new pooled residual. Even on the two sparse examples it contains the actual carried middle pair and every point term left unprojected. The bounds here do not establish the overall 0.004 target or a bound on the other image residuals.

## Replay

Run `bash highcost/check.sh` from the research directory. [The price generator](../lowcost/tariffs.py) regenerates the price grid and the replay checks its digest before each calculation. The 14 reported bounds use [the high-cell calculation](high.py), [the combined costs](combined.py) and [the low-moment refinement](sharper.py). [The low-cell check](low_checks.py) uses the errors before rounding. Take only the unclipped 19040 rows of [the output](sharper.log). The other rows test the secant inequality at different cutoffs and omit the clipping fee. [Independent controls](control.py) check each reported ceiling, reverse the price scan, compute the spectral moments via cumulants, add sites to get the one-cell moments and verify both sparse examples by forward placement.
