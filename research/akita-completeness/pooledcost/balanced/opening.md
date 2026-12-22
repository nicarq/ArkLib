# The common point and all 4,096 attempts

Use the [experiment and tests](README.md). The opening point for a prospective L2 proposal is shared across its columns. The calculations below average that one point. They make no independence claim about column failures.

## The measure before the point

At an actual L3 input let E be the list of the 512 column energies. The [one-attempt bound](rounding.md) gives
$$
 q(E)=\min\left(1,\frac1{512\cdot10^9}
     \sum_j C_{\lceil E_j/50\rceil}\right)
$$
as an upper bound on rejection, where [the new levels](reprice.log) are constant at $512\cdot10^9$ from index 2850. The actual probability of exhausting the 4,096 fresh attempts is at most $q(E)^{4096}$. We can enlarge the energies uniformly in the successful candidate index by using the binary cap below.

Write a for the setup, one proposal at each of L0 and L1, and one set of prospective L2 masks. This raw law keeps earlier stops. Write p for the conditional point mean of the enlarged $q^{4096}$, with zero on stopped and exceptional prefixes. A prospective L2 failure has zero contribution. [The first-passing comparison](../../residue/argument.md#first-passing-proposal-and-l3-attempts) costs at most $200/199$ at L2 and [the earlier density](../guards.md) is at most $1.000421$. These comparisons apply to nonnegative costs on selected values and fresh continuing draws. They do not condition a specified nonce on passing.

Pay the [fixed-word exception](../../pointcost/all_openings.md#joint-fee) and the [T1 half exceptions](../../shifts/argument.md) through row 108 once on the selected prefixes. Their sum is at most
$$
 204/10^{12}+(251/250)\,218\cdot2^{-289}<e=205/10^{12}.
$$
Consequently $\Pr[H_3]\le e+F\mathbb E_a p$ with $F=1000421/995000$. A joint restriction measurable on the selected L2 masks and earlier values can be retained on the raw side. No mass is divided by the chance of reaching a level.

## Physical columns

Use [the corrected layout](../../reference/model.py) and [the packed coordinates](../../law/prefix.hpp). With slots counted from zero, planes $b=0,1,2$ use the two channels $171(j-b)\bmod512$ and its translate by 512. For an integer scalar z write $d(z)=((z+8)\bmod16)-8$. The first two planes use $d(z)$ and $d((z-d(z))/16)$. A plane contains the same 128 logical coefficients per channel at weights one for multiples of four and two otherwise. Each channel has total weight 224. On an invalid three-digit decomposition take the high pair energy $h_j$ to be zero. On a pass put
$$
 Y_j=d_j+h_j,\qquad E_j\le b_i+Y_j+O_j,\qquad
 b_i=19264+4816m_i+224\,1_{\{i=1,2\}} .
$$
Use the [signed deviation](README.md#what-to-measure) for $d_j$. The four consecutive bands have sizes $(80,160,32,240)$, image multiplicities $(5,4,5,5)$ and bases $(43344,38752,43568,43344)$. $O_j$ is the actual opening energy on the first 240 columns, zero on the rest. The binary cap covers the point-dependent bits too. Each pair costs at most 28,672 and each image cell at most 14,336. Thus $d_j\le85680$, $Y_j\le114352$. Only $x_j=50\lceil(Y_j)_+/50\rceil$ is needed in the tables.

## Conditioning on a large retry power

Set $\delta=1/65536$. For $p\ge\delta$ choose any row $[\ell,u]$ of [the intervals](intervals.txt) containing p. The upper endpoints are the preceding lower endpoints starting at one. Its last integer divided by $10^6$ gives $r>0$ with $r^{4096}\le\ell$, checked by integer powers.

Write $n=4096$. Integrate $(n+1)r q^n\le nq^{n+1}+r^{n+1}$ to obtain $\mathbb E q^{n+1}\ge rp$. For point prices $B_b$ that sum to at least q, suppose
$$
 \mathbb E (B_b-t_b)_+\le p(c_b-t_b).
$$
Then $\mathbb E q^n B_b\le p t_b+\mathbb E(B_b-t_b)_+\le pc_b$. Sum over b and divide by the same positive p to get $r\le\sum_b c_b$. This is [JointRetry.survival](../pool/modules/RetryGate.lean). The groups here are 30 blocks of eight opening columns and 272 individual nonopening columns.

## Obtaining the point prices

Use $L=16384$ ticks per $10^9$ price units. For a nonopening column use its rounded-up price
$$
 v_i(x)=\left\lceil L C_{\lceil(b_i+x)/50\rceil}/10^9\right\rceil.
$$
The corresponding constant threshold and payment are both $v_i(x)/(512L)$.

On an opening column build an increasing convex sequence by starting with $G_0=C_0,\ G_1=C_1$ and taking $G_k=\max(C_k,2G_{k-1}-G_{k-2})$. Extend at the last slope. Interpolate at $(E+49)/50$ and scale by $L/10^9$ to obtain X. This covers the integer-energy staircase. Use the continuous function X on actual energies.

The two middle integers of each row in [intervals.txt](intervals.txt) specify positive rates a, one per opening band. Set $N=\lceil100L/a\rceil$, $b=(N+1)/N$, $Q=2^{32}-99$, $\rho=(2^{32}/Q)^4$ and $\epsilon=9/(2Q^2)$. On the auxiliary grid let $U=56\sum_{k=1}^4 D_k^2$ for independent uniform digits from −8 to 7. At column j put $z_j=\lceil X(b_i+x_j+U)\rceil$. [opening.py](opening.py) supplies $c_j\ge0$ with
$$
    \rho\big(\mathbb E b^{z_j-c_j}\big)^8\le\ell .
$$
Use $v_i(x_j)=c_j+1$. The grid calculation first subtracts the maximum tick m, sums the upward-rounded powers over all $16^4$ tuples and multiplies by an upper bound on $b^{m-c_j}$. Signed integer powers use binary powering with upward rounding on a $2^{-70}$ mesh. The code tests the returned integer by cross multiplication. Above $x_j=60000$, taking $c_j=m+4N$ works since $b^{4N}\ge5$ and $\rho/5^8\le\ell$.

On each block write $c=\sum c_j$, $X_*=\sum_j X(b_i+x_j+O_j)$. Use $X_* /(512L)$, $(c-N)/(512L)$ and $(c+8)/(512L)$ for its price, threshold and payment. By [the four-word comparison](../../fourword/README.md), the increasing convex block hinge obeys
$$
 \mathbb E_{\rm point}(X_* - c+N)_+
 \le \rho\,\mathbb E_{\rm grid}\left(N+\sum_j(z_j-c_j)\right)_+
       +\epsilon(8\cdot1100L+N).
$$
The hypotheses include the actual split into two groups of four, the frequency test and the bound on fixed words on the good prefix. The continuous guide is below $1100L$ on the required domain. Only on the comparison grid do the eight coordinates use independent copies of U. For every signed integer k, $(N+k)_+\le Nb^k$. The product bound gives at most $N\ell$ for the first term and the integer check gives at most $8\ell$ for the second. This proves the required inequality since $p\ge\ell$. [JointRetry.grid_hinge](../pool/modules/GridRetry.lean) proves the implication with its comparison and moment hypotheses.

Thus, for every fixed a with $p\in[\ell,u]$,
$$
    r\le\frac1{512L}\sum_j v_{i(j)}(x_j).
    \tag{1}
$$
The [next step](events.md) uses the same p for every term in (1).
