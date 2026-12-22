# An upper bound from the energy on the same mask event

For every admitted input and ordinary query fixed before the [shared ideal setup](../../historymass/README.md#experiment), under the physical comparisons below,
$$
                 \mathbb E[1_{R_2}D]\le 11.893411201. \tag{1}
$$
This improves [12.328955858](../columns.md) for the [original response charge](../law.md). This charge can exceed one. The joint diagnostic still needs it and the [two image terms](../../residualrank/response.md#integrating-the-test) to fit 0.000100309. The 73,231-byte schedule, retry limits and admissible requests are unchanged.

The important distinction is which quantities are known **at the prefix**. The carried-middle estimate holds on every prefix. The two marked low moments hold there outside a charged exception. The remaining low estimate depends on a parity count which can be correlated with all the image prices. We maximize over the image bin **at each parity count** and integrate only afterwards.

## Setup and the physical contributions

Keep [the original law](../law.md) including the single reused tape, independent coins at fresh labels, whole passing values, proposal stops and the one common opening point. Use the six radix-eight L0 digits in [the corrected model](../../reference/model.py), the L1 and L2 packing and layout in [history.hpp](../../moving/history.hpp) and [prefix.hpp](../../law/prefix.hpp), and the [original price tables](../../lowcost/tariffs.py). Write $S=512\cdot10^9$, $\alpha=3/5$, $\beta=37/25000$, $\gamma=200/199$ and $g=S-\alpha\,509958579976$. Here $\beta$ is the pre-selection credit called $\beta_0$ in the response calculation. Let $Y$ be the sum of column prices capped at S on enabled passes and zero otherwise. Set $V=\sum_j W_j$. The proposal is $P=(Y-\alpha V)_+$ and the charge is $D=(\gamma/g)m(x_D)(\mathbb E P-\beta V)_+$, using the actual multiplier in $[0,5]$. The inner expectation uses one prospective L2 draw before selection. The reached measure is a subprobability.

The [zero input](../../zerorow/README.md) has zero charge. Otherwise choose an active root row i once. Use the [low-side layout](side/overlap.md) with the live rows of [the local comparison](../../shifts/argument.md). These are the rows through 108 with a nonzero fixed Z0 or E0 entry or a slot from a nonzero matrix row. Their residues A modulo four depend only on the input and setup-independent L0 coins. Except at raw cost $2^{-128}$, a nonzero Z0 slot is available on a pass by [activation](../activation.md). Put $d=|A|\ge1$.

Each physical column j receives the two channels $p=171(j-a)\bmod512$ and $p+512$ on plane $a=0,1,2$. Each channel uses one cell from each of 30 blocks. The signs and colex mask are shared across all cells of a block. The weights of the 128 output digits are $2-1_{4\mid t}$, summing to 224. Each side has energy at most 14,336. Extend the low and carried-middle digits over stops by their balanced residues, and put the high energy equal to zero on an invalid decomposition. We use these four contributions.

* Choose one live row r per residue in A. In the all-eight-slice case with $d=1$ take both opposite residues modulo eight by [the start count](side/overlap.md#geometry-before-the-setup). Mark its 128 T1 cells from slot $15808+128r$, including the second half of row 108 when used. Mark the 176 T0 channels at $48((16768+11i+u)\bmod256)+k$ modulo 1024 with $0\le u<11$ and $0\le k<16$. At an overlap use the T0 mark. These choices are fixed before integrating the tape. Both low sides can be marked.
* Every column has [one side supplied by F0](side/digits.md). Use its [conditional bound](side/conditional.md) when that side is unmarked. On any remaining unmarked side use the constant 14,336. The implementation permits both possible edge placements as applicable.
* The [carried-middle pair](middle/README.md) has 33 upper hinge values including the endpoint. Its inputs may be arbitrary. It requires no independence from the low sides.
* The [high pair](cutoffs.md#high-inputs) uses the actual preceding cells and a ceiling $(h,s,k)$ depending on d and the presence of the T1 window in the high column. There is a centered random variable X such that $H\le h+X$, $\mathbb E X^2\le s^2$, $\mathbb E X^4\le k^4$. See the [exact numbers](quote.log).

For a marked side B, put $X=B-4816$. At the fixed prefix, write $\mu=\mathbb E_m X$, $\nu=\mathbb E_m X^2$ for the raw mask moments. By [the marked moment inequality](../../lowcost/low_charge.md#a-conditional-moment-from-one-channel) and [the one-slot estimate](../slots.md), the **raw second norms over prefixes** of $\mu$ and $\nu-157352$ on reach and local rank success obey

| Source | First error | Second error | Sides charged |
|---|---:|---:|---:|
| T0 | 0.001734790 | 16.629482 | 176 |
| T1 | 0.000000193 | 0.011369 | at most 512 |

These are the ceilings before the final integer rounding in [tailsingle.py](../../lowcost/tailsingle.py), with source indices 4 and −1. The T0 charges use a fixed root row throughout. For the T1 charges fix the L0 coins, use the chosen half alone and integrate over the coins. [The overlap proof](side/overlap.md#integrating-the-marks) gives the extension to row 108. For the two errors $b_1,b_2$ charge $(b_1/4)^2+(b_2/(425^2-157352))^2$ per side by Markov's inequality. Outside the union we have $\mathbb E_m B\le4820$ and $\operatorname{Var}_m B\le425^2$.

## Pricing a common event

Given a mask event of mass p and a nonnegative energy Z, write $I_Z$ for the integral of Z over that event. Use the least of a finite list of affine upper bounds on $I_Z$ as a function of $0\le p\le1$.

1. A hinge estimate $\mathbb E_m(Z-t)_+\le b$ gives $tp+b$. For the carried middle these are $t=896i$, $b=224b_{4i}/10^6$ for $0\le i\le32$. For the F0 side take $t=224i^2$, $0\le i\le8$ and the conditional ceiling $C_t(N)$ of [the parity calculation](side/conditional.md#count-all-odd-packed-inputs-before-the-l2-support). Here N counts odd packed inputs, called H there. Round those ceilings upward to millionths after maximizing over consecutive bins of six values of N starting at zero, with the last bin truncated at 128.
2. Suppose $Z\le h+X$, $\mathbb E_m X=0$, $\mathbb E_m X^2\le s^2$. Take the cap times p, the upper mean h and the lines $hp+ap+b(1-p)$ for $a,b>0$, $4ab\ge s^2$. With u the event indicator, multiply the centered inequality by $4(a+b)$. Its pointwise slack after adding the mean-zero term $4bX$ and the moment allowance $X^2-4ab$ is $(X-2a)^2$ inside the event and $(X+2b)^2$ outside. This covers marked sides with $h=4820$, $s=425$ by centering at their actual means.
3. On the high pair use in addition $(h+a)p+b$ when $256a^3 b\ge27k^4$. The pointwise inequality follows from
$$
27X^4-256a^3 X+256a^4=(3X-4a)^2(3X^2+8aX+16a^2)\ge0.
$$
[EventPlanes.second and fourth](../pool/modules/EventPlanes.lean) check these implications for arbitrary raw weights. [curves.py](curves.py) uses positive integer a starting at eight, increasing by a factor 1.3 rounded up. It rounds b upward to millionths and the final slope upward to a nonnegative integer. The unused lines are optional.

The resulting function of p is concave, starts at zero, and has nonnegative decreasing slopes. Read those slopes as a decreasing step function on the unit interval. Round each interior breakpoint **upward** to a multiple of $10^{-9}$, extending the larger value. Its integral over $[0,p]$ still bounds $I_Z$. For each column put all the step functions on the **same** interval, add their values and any constant unmarked energy, and call the sum J.

This construction bounds the mean of every increasing convex piecewise-linear price of the sum. For a hinge at t take the actual event where the sum exceeds t. Subtracting $tp$ from its integral gives a bound by the integral of $J-t$ over $[0,p]$, hence by the integral of $(J-t)_+$ over the whole unit interval. An increasing convex polygon on the nonnegative range is a constant plus a positive linear term and nonnegative multiples of hinges. For the Lean formulation split the comparison interval at all steps. The weight z on each piece is the fraction lying in $[0,p]$. This gives the common weight required by [AlignedEnergy.majorizes and price](../pool/modules/AlignedEnergy.lean). The step functions are comparison prices only.

## From energies to column prices

For each band $i=0,1,2,3$ in order use sizes $(80,160,32,240)$, image counts $m=(5,4,5,5)$ and binary bounds $b=(0,224,224,0)$. Put $e=\lfloor s_j/m_i\rfloor$ for the actual image energy $s_j$. Then $s_j\le m_i(e+1)-1$ and $W_j\ge m_i(p_i(e)-1)$. [quote.py](quote.py) checks an increasing convex minorant of the rounded cell price $p_i$, less than one unit below it at every integer. Jensen applied to the individual cell prices gives this lower bound, and so does the pooled tariff by definition.

From the ascending rejection table C in steps of 50 form $G_0=C_0,G_1=C_1$ and $G_l=\max(C_l,2G_{l-1}-G_{l-2})$. Continue the final slope and interpolate linearly. For integer energy x the price is covered by $F(x)=G((x+49)/50)$. For columns below 240 use the guide
$$
 K(x)=(2^{32}/q)^4\mathbb E_* F\left(x+56\sum_{a=1}^4 d_a^2\right)
       +\frac9{2q^2}F(x+14336),\qquad q=4294967197.
$$
Here the four independent uniform digits on $[-8,7]$ occur only in the guide. Elsewhere take $K=F$. Bound the binary columns before using [the four-coordinate opening comparison](../../fourword/residual/README.md), with [the common prefix exception](../../pointcost/all_openings.md). At fixed masks this is the convex test on the original shared opening point. It uses `FourWord.Physical.actual` with the actual prime, the fixed-word digit bound, and the bias and digit injection hypotheses in that comparison. Dropping stops against the resulting nonnegative price is valid.

Thus the mean uncapped contribution on enabled passes minus $8W_j$ is at most
$$
  \max_{0\le e\le14336}\left\{
     \int_0^1 K\big(J(u)+b_i+m_i(e+1)-1\big)\,du-8m_i(p_i(e)-1)
                      \right\}. \tag{2}
$$
This is a conditional estimate at the original prefix, without any distributional assumption about the images. The checker rounds the guide upward at multiples of 50, interpolates, and rounds the integral upward at image bins divisible by 64. It interpolates the upper endpoints of that integral to cover all intervening bins, then subtracts the exact price floor at each integer. Both interpolations are justified by convexity of the unrounded function, without a convexity claim about its roundings.

## Paying for the parity counts and selection

On each of 224 classes let $f_j(N)$ be the resulting upper price and $a_j$ its minimum. For a constant price simply use $a_j$. Otherwise put $T=(64-N)/64$ and choose a quadratic $c_0+c_1T+c_2T^2\ge f_j(N)$ by checking all 129 counts. Take $c_1,c_2\ge0$ summing to the range of $f_j$, and take the least integer intercept that works. Minimize the resulting cost over the 65 tested splits. The [first two span moments](side/conditional.md#moment-bounds-keeping-the-actual-span-of-each-parity-label) give an integrated upper $v_j$ by substituting their ceilings. This step is on the full raw extension for each fixed L0 draw. The polynomial minus $a_j$ is nonnegative on that whole extension. Restrict only this nonnegative upper, before expanding moments.

A layout consists of the selected row residues modulo eight, $i\bmod64$, F0 edge choice and slice class. [Enumeration](quote.log) gives
$$
 a_*=-7813954196\le\sum_j a_j,\qquad \sum_j v_j\le187551327903.
$$
For each good prefix the error $e=\sum_j f_j(N)-a_*$ is nonnegative, with $\mathbb E Y\le8V+a_*+e$. At an exceptional prefix use $e=S-a_*$. The exception includes the marked moment test, cancellation at L0, local rank losses, sparse L1 overflow, T1 energy and spectral tails and the common opening exception. [transfer.py](transfer.py) computes their selected mass ceiling $\eta=123016351/10^{12}$, using [the early density](../guards.md) only on raw terms. The layout depends on the fixed input and L0 coins, so integration of the good error and then [first-passing transfer](../../halfrows/transport.md) give
$$
 \int e \le (1000421/10^6)(187551327903-a_*)+(S-a_*)\eta.
$$

Finally put $k=(S-a_*)/8$ and $b=24438934563\ge\int e/8$. [PooledColumns.integrate](../pool/modules/PooledColumns.lean) with chord factor $1/2$ applies since $2\alpha k\le S$, $(\alpha+\beta)k\le S$ and $2(\alpha+\beta)\le8$. [AlignedBudget.ceiling](../pool/modules/AlignedBudget.lean) verifies (1) from the price and integrated error inequalities above. It retains the original multiplier, bounded above by five. The physical identifications, moment arguments and finite computations supplying those two hypotheses are outside Lean.

The [second calculation](cutoffs.md) improves a sufficient tail test. It does not supply its probability. Both calculations replay in [the shared experiment](../../leanpool/experiment.py) with a freshly generated tariff.
