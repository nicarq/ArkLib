# A single low and middle energy test for every fixed input

## Overview

Keep the honest fixed request, ordinary query, ideal setup, repeated addresses and direct 73,231-byte schedule of [historymass/README.md](../../historymass/README.md). Keep **the original** response charge of [residualrank/response.md](../../residualrank/response.md). Under the prior physical and sampler results listed below, the sufficient test is
$$
 10^9\mathbb E[1_{R_2}D] \le 2.525+20799\,\mathbb E_{\rm raw}[(T-1480)_+].
 \tag{1}
$$
Here $T$ is a weighted sum of fourth powers in parts per million. One raw draw through L2 suffices to define it. At L2 it needs just the low and carried middle residues. It needs no high response digits, opening point, pass test, conditional mask mean, image rank or active row test. It still needs the earlier S2 cells and original T2 image energies. There is no restriction on their values.

For example, $\mathbb E_{\rm raw}[(T-1480)_+]\le4.8$ would give **99,838 ppb** for the response. This is a sufficient threshold. The raw expectation bound remains open. The other image costs in the original exhaustion estimate remain separate.

## A smaller test on the same draws

The [neighboring-digit comparison](envelope.md) replaces $T$ by a pointwise smaller or equal statistic. It also gives a sufficient event using just the low and carried middle digits. With $E$ denoting the enabled raw prefixes with nonzero multiplier,
$$
 10^9\mathbb E[1_{R_2}D]\le3+12\,415\,777\,081\,
 \Pr_{\rm raw}\!\left[E,\ \max_j (L_j+M_j)>16971\right].
$$
One may use the smaller weighted event in [equation (3)](envelope.md#a-signed-polynomial-and-an-upper-bound-for-the-pooled-price). No bound of the required size has been proved for the event. If each active channel's two residues are distinct across all channels, the [charge is exactly zero](envelope.md) at that prefix. The result keeps all the original caps.

## Key quantities

Write $S=512\cdot10^9$, $g=S-3(509958579976)/5$, $\gamma=200/199$, $\beta_0=1480/10^6$, and $a=3V/5$. Keep $s_j,W_j,V=\sum W_j$ from [lowcost/low_charge.md](../../lowcost/low_charge.md) and the three original multiplier branches $m(x_D)$ from [residualrank/response.md](../../residualrank/response.md). Put $r=\gamma m(x_D)/g$. On a reached prefix with $a\le S-g/100$,
$$
 D=r(\mathbb E_{\rm proposal}P-\beta_0 V)_+.
$$
The zero branch of the multiplier still applies, including when a test below is loose. In the raw experiment set $T=0$ before reaching L2 or on $a>S-g/100$. Extend every L2 mask draw through stops by the residue convention below, independently of the opening point.

### Image term

The first 240 columns form 30 consecutive blocks of eight. All eight columns of a block are in a single band $i=0$ or $1$, with image multiplicity $m_i=5$ or $4$. For each block $b$ put
$$
 V_b=\sum_{j\in b}W_j,\quad k_b=\lfloor V_b/\max_{j\in b}W_j\rfloor,
 \qquad e_b=\max_{j\in b}\lfloor s_j/m_i\rfloor .
$$
Round $e_b$ up to the first cap in the table. Set $\delta_b$ to the entry for $k_b$. There is always an entry. No cutoff on this test is required. Put $\bar\delta=\sum_b V_b\delta_b/V$. The other 272 columns have fee zero. Values here use scale 1600.

| Band | Cap | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 5500 | 29395 | 7034 | 466 | 37 | 5 | 1 | 1 | 1 |
| 0 | 6000 | 31777 | 10101 | 1031 | 72 | 9 | 2 | 1 | 1 |
| 0 | 7000 | 35120 | 15943 | 7223 | 2111 | 33 | 6 | 2 | 1 |
| 0 | 8000 | 37428 | 20797 | 13584 | 9660 | 7369 | 5963 | 5080 | 4495 |
| 0 | 10000 | 40143 | 27846 | 22938 | 20514 | 19201 | 18445 | 17991 | 17705 |
| 0 | 14336 | 42622 | 35923 | 33591 | 32572 | 32085 | 31824 | 31689 | 31611 |
| 1 | 5500 | 23042 | 2364 | 115 | 9 | 1 | 1 | 1 | 1 |
| 1 | 6000 | 25569 | 3685 | 193 | 15 | 2 | 1 | 1 | 1 |
| 1 | 7000 | 29857 | 7655 | 545 | 43 | 6 | 1 | 1 | 1 |
| 1 | 8000 | 32977 | 12304 | 2857 | 121 | 15 | 3 | 1 | 1 |
| 1 | 10000 | 37057 | 20412 | 13156 | 9192 | 6859 | 5427 | 4522 | 3925 |
| 1 | 14336 | 40921 | 30982 | 27196 | 25405 | 24471 | 23950 | 23646 | 23458 |

### The two fourth powers

Take the actual packed S2 input as 30 blocks of 1024 vectors of length 128. The energy $U_j$ is the sum of squared entries in the 60 vectors with cell indices $171(j-2)\bmod512+512k$ for $0\le k<60$, where the reduction precedes the addition. Define
$$
 H_j^*=14+0.002424 U_j+(0.001286 U_j-104)_+,
 \qquad H_*^4=V^{-1}\sum_j W_j (H_j^*)^4.
$$
This is a prefix calculation. For the one prospective L2 mask set form the original negacyclic responses $z$. At each scalar compute the balanced low digit $d(z)=((z+8)\bmod16)-8$ and the carried middle digit $d((z-d(z))/16)$. These formulas extend across failures. Let $L_j,M_j$ be the two low and two middle cell energies in column $j$. Plane $d=0,1$ uses channels $171(j-d)\bmod512$ and its translate by 512. Each cell energy uses weights $2-1_{4\mid i}$. All columns share all masks. Put
$$
 Z=V^{-1}\sum_{j=0}^{511} W_j (L_j+M_j-19264)_+^4,
 \qquad
 T=\bar\delta+\frac{1480\cdot1580^3}{1600^4}
 \left(\frac{Z}{1100^3}+\frac{H_*^4}{480^3}\right).
 \tag{2}
$$

There is a stronger version with a conditional mean. Outside a common exceptional set of reached mass below 0.204 ppb,
$$
 D\le r V 10^{-6}
 \left(\bar\delta+1480\left(\frac{(\mathbb E_m Z)^{1/4}+H_*}{1600}\right)^4-1480\right)_+.
 \tag{3}
$$
Here and below $m$ in a conditional expectation denotes the original unselected L2 masks. In particular $D=0$ there whenever $\bar\delta\le72$, $H_*\le480$ and $\mathbb E_m Z\le1100^4$. The first condition follows if $e_b\le6000$ and the heaviest column has at most a quarter of its block's weight in every opening block. The second follows if $U_j\le153000$ everywhere. These stronger conditions are optional. The exact sum $72+1480(1580/1600)^4$ is below 1480.

## How the bound works

### A symmetric comparison for unequal weights

Fix the entire reached prefix. On a prospective draw write $N_j=L_j+M_j+H_j$ with $H_j$ the true high pair on a valid mask, and zero high pair if the mask does not admit the decomposition. Thus $0\le N_j\le86016$. Bound binary energy by 224 in columns 80 through 271 **before** any opening averages. Drop stops only after taking nonnegative upper bounds. Use the sum of positive excesses over the 30 blocks with allowance $3V_b/5$ and 272 separate remaining columns with allowance $3W_j/5$. This bounds the original capped pooled excess by subadditivity.

Use the four-word comparison described below, with the convex price guide of [fourword/grid.py](../../fourword/grid.py). Condition on the prospective masks. Within each block this gives density $\rho=(2^{32}/q)^4$ times the expected excess under eight independent opening energies
$$
 U_j^*=56\sum_{u=1}^4 d_{ju}^2,\qquad d_{ju}\text{ independent uniform on }\{-8,\ldots,7\},
$$
plus $\epsilon=9/(2q^2)$ times the maximum excess, where $q=4294967197$. This independence belongs to the comparison alone. No multiplication of laws across blocks is used.

For each band and cap let $R(n,u)$ be the increasing normalized price table defined below. It dominates the guided column price divided by $W_j$ at mask energy $n$ and opening energy $u$ for every allowed column in the block. Start with $p_j=W_j/V_b$. Since $p_j\le1/k_b$ and $\sum p_j=1$, $p$ is a convex combination of uniform averages on $k_b$ distinct columns. Indeed the vertices of this capped simplex have at most one coordinate strictly between the bounds by opposite perturbations. The sum forces no such coordinate. Jensen on the hinge therefore reduces the upper bound to equal subsets with their original aggregate weights.

For any such subset of size $k$, define
$$
 F(n_1,\ldots,n_k)=\mathbb E\left[\left(k^{-1}\sum_j R(n_j,U_j^*)-3/5\right)_+\right].
$$
This function is symmetric and supermodular. For fixed opening energies each coordinate contributes an increasing summand. For two lists, taking coordinatewise minimum and maximum preserves the sum of the two totals and moves their extremal values apart. Convexity of the hinge proves the supermodular inequality. Independence and identical laws of the auxiliary energies give symmetry after expectation. Thus
$$
 F(n_1,\ldots,n_k)\le k^{-1}\sum_{j=1}^k F(n_j,\ldots,n_j).
 \tag{4}
$$
To see this, stack the $k$ cyclic shifts as rows and apply a fixed sorting network to the rows, replacing each pair by coordinatewise minimum and maximum. The sum of row values cannot decrease. Each column sorts the same list, so the final rows are constant. The deterministic upper bound for the TV term uses $u=14336$ in every column and has the same property. Returning to the original weights after the subset decomposition now leaves only univariate tests. This argument is pointwise in the mask energies.

[The Lean proof of the diagonal inequality](../pool/modules/Sorting.lean) instead maximizes the difference between the two sides of (4) on the integer box bounded by the largest entry. The difference remains symmetric and supermodular. Take a coordinatewise maximal maximizer. Swapping two coordinates gives another maximizer. Their coordinatewise maximum must maximize as well, so all coordinates coincide. The difference vanishes on every constant vector.

[The weight lemma](../pool/modules/ColumnWeights.lean) fixes the event where the full weighted excess is positive. At that event the comparison becomes linear in the weights. The largest $k$ coefficients bound its value among weights in $[0,1/k]$ with sum one. [The product calculation](../pool/modules/ExpectedHinge.lean) supplies symmetry and supermodularity. [Hinge.weighted_comparison](../pool/modules/Marginal.lean) combines the weight lemma, the [equal-subset estimate](../pool/modules/HingeBound.lean) and the product marginal identity for both the density and variation terms. Use $w_j=W_j/V_b$, $b=1/k_b$ in that declaration and the grid atoms from the four-digit distribution. The definition of $k_b$ ensures these weights satisfy its hypotheses.

### Exact prices and discretization

The ascending levels $C_\ell$ and cell tariffs $p_i(x)$ come from the supplied `prices.json`. Their joint SHA-256 matches the digest in [lowcost/tariffs.py](../../lowcost/tariffs.py). Use the increasing convex knots $G_0=C_0$, $G_1=C_1$, $G_l=\max(C_l,2G_{l-1}-G_{l-2})$, then extend the last slope. At integer energy $E$, the linearly interpolated guide at $(E+49)/50$ covers $C_{\lceil E/50\rceil}$ including its constant tail. Use the continuous convex guide in the point comparison first. Only on the auxiliary grid round it up as follows.

Group the possible $x=\lfloor s_j/m_i\rfloor$ in intervals $[l,r]$ of at most eight consecutive integers, restarting after each cap. In an interval use $s_j\le m_i(r+1)-1$ and $W_j\ge m_i(p_i(l)-1)>0$. The latter uses the original pre-rounding convex guide in [highcost/high.md](../../highcost/high.md). Put $B_i=224$ in bands 1 and 2 and zero elsewhere. For the opening bands define
$$
 R(n,u)=\max_{[l,r]}
 \frac1{204800}\left\lceil
 \frac{204800\,G_{a+\lceil n/50\rceil+\lceil u/50\rceil}}
 {m_i(p_i(l)-1)}\right\rceil,
 \quad a=\left\lceil\frac{m_i(r+1)-1+B_i+49}{50}\right\rceil .
$$
Take all intervals through the chosen cap. In the other two bands $m_i=5$, use $u=0$, drop the 49 in $a$, and take all intervals through 14336. This covers the actual step price directly.

At each $n$ bin, round each reference value $50R(n,U_j^*)$ independently to adjacent integers preserving its mean. Jensen bounds the hinge upwards. A single rounded value has denominator $A=16^4\cdot4096=2^{28}$. For the sum $Y$ of $k$ rounded values use
$$
 \mathbb E (Y-30k)_+ = \mathbb E Y-30k +
 \sum_{d<30k}(30k-d)\Pr[Y=d].
$$
The checker takes integer power convolutions through degree 239 with base $2^{232}>A^8$, so there is no carry or truncated contribution to the displayed coefficients. Divide by $50k$ to give the upper diagonal cost $f_k(n)$. Write $q_k(n)=\rho f_k(n)+\epsilon(R(n,14336)-3/5)_+$. On the two bands without openings use $q_1(n)=(R(n,0)-3/5)_+$ directly.

For every bin number $v=0,\ldots,1721$, the integer fee $\delta$ in [the log](certificate.log) covers
$$
 10^6 q_k(50v)-1480\left(\frac{(50v-49-19664)_+}{\lambda}\right)^4.
$$
Here $\lambda=1600$ for the displayed table. This uses the largest cost and smallest possible fourth power in each bin. Equations (4) and the fractional subset weights therefore yield
$$
 10^6 \mathbb E_{\rm proposal}P / V\le \bar\delta+
 \frac{1480}{\lambda^4 V}
 \sum_j W_j\mathbb E_m (N_j-19664)_+^4 .
 \tag{5}
$$
This is also a direct test with the original mask energies if they are easier to study. Any one of the other four scales in the log can replace 1600 together with its own fees in (5) at a prefix, before drawing masks. For unequal columns one may lower $V_b\delta_b$ to the minimum of $\sum_{A\ne\varnothing}|A|w_A\delta(A)$ over nonnegative subset weights with $\sum_{A\ni j}w_A=W_j$. Each subset has its own cap and size. The same Jensen proof applies and the fourth-power coefficient is unchanged.

### Integrating the high pair

Use $Q_j$ for the weighted squared raw integer responses in the high pair, before digit extraction. The colex counts and raw fourth moment of [mixedcost/README.md](../../mixedcost/README.md) imply, with $c=5/258048$,
$$
 \mathbb E_m Q_j\le54.408 U_j,\qquad
 \|c(Q_j-\mathbb E_m Q_j)\|_{4,m}\le1.774(0.00014 R_j)+11 .
$$
The autocorrelation norm of [pairenergy/spectrum.md](../../pairenergy/spectrum.md) satisfies $R_j\le8U_j$ by the 64 conjugate pairs. Both estimates are at fixed S2, with no input rank test. Use the scalar inequality from [highcost/high.md](../../highcost/high.md), $126976d_{\rm high}^2\le 3z^2+83776$. Hence, with $c'=3/126976$,
$$
 H_j\le296+0.001286U_j+c'(Q_j-\mathbb E_m Q_j).
$$
It also holds for the zero high extension since the right side is nonnegative. The ratio $c'/c=189/155$ bounds the centered fourth norm at the new scale by $14+0.002424 U_j$. Thus $\|(H_j-400)_+\|_{4,m}\le H_j^*$. One can replace the term $0.002424 U_j$ by $0.000303 R_j$ when that norm is available. Minkowski in the product of the raw mask probability and the column weights $W_j/V$ bounds the fourth root of the normalized sum in (5) by $(\mathbb E_m Z)^{1/4}+H_*$. This proves (3). It requires no independence between the high pair and the other digits.

### One raw trajectory

Convexity of $t^4$ with weights $1100/1580$ and $480/1580$ gives
$$
 ((\mathbb E_m Z)^{1/4}+H_*)^4
 \le1580^3(\mathbb E_m Z/1100^3+H_*^4/480^3).
$$
Apply the hinge after the conditional expectation, then move it inside by Jensen. On enabled prefixes $V\le5(S-g/100)/3$, $r\le5\gamma/g$. For the nonnegative raw statistic use the early selection comparison $d=1.003291$ from [residualrank/response.md](../../residualrank/response.md) through L1. Keep all earlier stops at zero. The coefficient in ppb is at most $1000d(5\gamma/g)\,5(S-g/100)/3<20799$. The opening exception costs at most $0.204(5\gamma/g)(S-(3/5+\beta_0)7726610880)<2.525$ ppb by the physical allowance floor in [zerorow/README.md](../../zerorow/README.md). [Transfer.trajectory](../../pooledcost/pool/modules/RawTransfer.lean) proves (1) conditional on the preceding comparison. Its `q j` is the mass of a raw prefix, and `w j` is the unselected probability of each common mask set there. To see the selection hypothesis, project the early histories onto setup, passing candidate values and the permitted continuation data. Use fresh continuation labels. Earlier nonce counters are fixed to their single-draw values for this comparison. Disabled prefixes have zero proposal and take $T=0$. The scale in `Transfer.units` is $10^{-6}\min(V,5(S-g/100)/3)$, equal to $10^{-6}V$ on enabled prefixes.

### Choosing the tolerance at a prefix

A more flexible version of (1) uses any $\lambda$ in [the log](certificate.log), its associated $\bar\delta$, and any $t>0$, chosen from the same projected prefix data before observing the masks. Replace $T$ by
$$
 T_{\lambda,t}=\bar\delta+\frac{1480(t+H_*)^3}{\lambda^4}(Z/t^3+H_*).
$$
Use the same convexity inequality at weights $t/(t+H_*)$ and $H_* /(t+H_*)$, taking the exact expression if $H_*=0$. When $\bar\delta<1480$ and $t=\lambda(1-\bar\delta/1480)^{1/4}-H_*>0$, this gives the identity
$$
 (T_{\lambda,t}-1480)_+
 =(1480-\bar\delta)\frac{t}{t+H_*}\,(Z/t^4-1)_+ .
$$
One may use (2) on any prefix where these hypotheses fail. The averaging step for high digits requires these choices before the masks.

For a bounded version of the low and middle term, set $C_V=10^6(S/V-3/5)$ and $K=1480\cdot1580^3/1600^4$. Replace (2) by
$$
 \min\{C_V,\bar\delta+K Z/1100^3\}+K H_*^4/480^3.
$$
Indeed, before taking the mask mean use the fourth-power convexity inequality directly on $(L_j+M_j-19264)_+$ and $(H_j-400)_+$ with the same weights. Only the second term needs the conditional high estimate. The pointwise bound $\min(C,A+B)\le\min(C,A)+B$ for $B\ge0$ proves this refinement. Capping both terms together after replacing the high term by its conditional bound would require more information.

If the six mask cells are available, another bounded version of (1) replaces $T$ with
$$
 T_6=\min\left\{C_V,\ \min_{\lambda}\left[
 \bar\delta_{\lambda}+\frac{1480}{\lambda^4 V}
 \sum_j W_j (N_j-19664)_+^4\right]\right\}.
$$
Here the minimum over all five scales **can** be taken after seeing the masks. The derivation of (5) bounds the conditional point mean at each fixed mask set before integrating out the high terms. The original cap is valid at that same stage.

A deterministic sufficient case of (3) uses only the input layout and two price checks. Call channel $p$ active when any of the 30 input vectors on it is nonzero. Suppose the indices $(3p+d)\bmod512$ for active $p$ and $d=0,1$ are all distinct. There is at most one nonzero low or middle cell per column, so $L_j+M_j\le14336$ and $Z=0$ on all masks. With $\bar\delta\le72$ and $H_*\le480$, (3) then gives zero on every good prefix. The [neighboring-digit estimate](envelope.md) removes both numerical checks from this example and also covers the exceptional opening prefixes. The frequency of the layout is unknown.

## Where the earlier results enter

For the opening comparison use [fourword/pool/modules/ExactSplit.lean](../../fourword/pool/modules/ExactSplit.lean), declaration `FourWord.Physical.actual`, for $q=4294967197$. Each eight-position slice at indices $a+16i$ splits into two parts of four, free on their active coordinates. The bound on constants from [pointcost/all_openings.md](../../pointcost/all_openings.md) holds off the stated common exception. With $w_a=2-1_{4\mid a}$ use Jensen on the joint convex upper price across the 32 parts with weights $w_a/56$ and energy multiplier 56. On any part the nonzero active frequencies have bias at most $9/q^4$ by [excess/argument.md](../../excess/argument.md). Parseval and Cauchy give TV at most $9/(2q^2)$ in dimension at most four. Uniform active words compare to the full balanced digit grid at density at most $\rho$ by injectivity. The fixed words have digit squares at most 16. Replace them in the grid contribution by independent digit strings using monotonicity and Jensen since the uniform mean square is 21.5. This gives the eight independent four-square energies used above. The proof relies on the prior written passage to the physical model, including fresh labels and reuse. The moment, selection and sampler identifications are written steps.

## Replay and limitations

Run `bash ../check.sh --kernel` here. [certificate.py](certificate.py) computes all 70 rows with integer and rational arithmetic. [checks.py](checks.py) uses 22 direct convolutions, rejects a one-unit reduction of either four-column fee at cap 6000, checks price bounds at 81,352 inputs, and tests the diagonal inequality in 336 small cases. [referee.py](referee.py) checks all 70 table rows with a separate dynamic program, the physical layout, the convex tariff minorants and the constants for the high pair. [examples.py](examples.py) independently reconstructs all low and carried middle energies by integer polynomial multiplication from the corrected S2 vectors and actual shared masks. Its packing base $2^{16}$ suffices since each signed convolution coefficient has magnitude at most $30\cdot31\cdot16<2^{15}$. It compares against all 12 recorded [pooledcost/samples.log](../../pooledcost/samples.log) capture digests.

In [the sample log](examples.log), columns give the case, draw, $V$, largest opening-block image average, smallest $k_b$, then ceilings of $\bar\delta,H_*,Z^{1/4},T$. The largest rounded $T$ was 798 in the 12 draws. Those are arithmetic controls on three prefixes. They cannot bound the missing raw expectation in (1) or the conditional mean in (3). The original expected response still requires a bound on the residual.
