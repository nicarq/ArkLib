# A carried middle pair with arbitrary inputs

At every reached L2 prefix in [the fixed honest experiment](../../../historymass/README.md#experiment), for each pair of 128-coordinate channels feeding one carried-middle column, let $M$ be the actual weighted sum of their carried-middle squares on one raw draw, extended through stops. At the grid $s=0,4,\ldots,124$,
$$
 \mathbb E_m(M-224s)_+\le 224\,b_s/10^6,
$$
where [the certificate](hinges.txt) gives the integer $b_s$ in order. In particular the first and last numbers are 45,791,626 and 72,784. There is an additional exact zero at $s=128$. The proof computes a joint law bound from two sites of one response, then applies convexity across sites and channels. It permits arbitrary dependence between the two channels and between columns.

## Masks and layout

All unlinked source paths are relative to the research root. Use `reference/model.py` for the six radix-eight L0 response digits. Use the L2 assembly in `moving/history.hpp`, the function `pack` of `law/prefix.hpp`, and the ideal sampler in `refs/stream.rs` and `powers/argument.md`. Number channels $p=0,\ldots,1023$. For fixed $p$, block $b=0,\ldots,29$ supplies the packed vector $x_b$ at $1024b+p$. Its entries have magnitude at most 16 and its squared norm is at most 14336. The packing identity follows from $(a+b)^2+(b-a)^2=2(a^2+b^2)$. For output index $i$, extend each vector by $x_{b,i+128}=-x_{b,i}$ and form
$$
 z_i=\sum_{b}\sum_{s\in B_b}\varepsilon_{bs}x_{b,i-s}.
$$
Every channel uses the same 30 supports and 930 signs. Each support is uniform on the first $2^{98}$ weight-31 colex subsets, independent across blocks. The signs are conditionally independent and fair. Since $|z_i|\le 14880<q/2$ there is no field wrap, with $q=2^{32}-99$.

Use $d(t)=((t+8)\bmod16)-8$ and $y(t)=d((t-d(t))/16)$. Both $d^2$ and $y^2$ extend through stops. Position $3p+r$ supplies plane $r$ to column $j=(3p+r)\bmod512$. Thus on plane $r=0,1,2$, the two channels are $171(j-r)\bmod512$ and that residue plus 512. In one such pair the energy weights are $w_i=2-1_{4\mid i}$, totaling 224 per channel. The first 12 blocks contain L1 responses, the interval $[12288,15808)$ contains E1, and $[15808,29696)$ contains the first 108.5 T1 rows. The last block includes the remaining T1 entries, quotients, binary terms and padding through index 30719. Each high pair reads at least 27 cells in that T1 interval. The remaining fixed terms in each successor column are the T2 images in slots $[3312,5712)$, one E2 opening for $j<240$, and at most 224 binary energy for $80\le j<272$. See [the placement calculation](../README.md).

## Two sites 64 apart

Fix one channel and write $U=\sum_b\|x_b\|^2\le430080$. Pair sites $i,i+64$ for $0\le i<64$. For one $i$ let $A_{bs}=x_{b,i-s}$ and $B_{bs}'=x_{b,i+64-s}$ for every possible shift. In the full list, each pair $(a,b)$ appears with its quarter-turn up to sign by the shift of 64. Thus for all $k,l$,
$$
 \sum_{b,s}(kA_{bs}+lB'_{bs})^2=(k^2+l^2)U.
$$
This equality is for all candidate sites. Restricting the sum to a sampled support could break it.

Put $J_i=y(z_i)^2+y(z_{i+64})^2$. The middle energy of one channel is $112\sum_{i<64}(w_i/112)J_i$. The counterpart for the other channel uses the same signs. Jensen reduces the claimed bound on $M$ to a bound on the $w_i/112$ weighted average of $\mathbb E(J_i-s)_+$ for each individual channel.

The following four lines give the upper bounds in millionths, read left to right.

```text
45791626 41886635 38196270 34723696 31448528 28465290 25634245 22966197
20469764 18126661 15927239 13938855 12075199 10352625 8882240 7498306
6244327 5160856 4224955 3479510 2824161 2267081 1806309 1437050
1084583 818214 636644 460334 296867 218347 145566 72784
```

For the support calculations, expand the first $2^{98}$ colex sets into complete layers. Starting with $R=2^{98}$ and $k=31$, take the largest $n$ such that $\binom nk\le R$. The free sites in this layer form an arbitrary $k$-set of $[0,n)$. Subtract $\binom nk$ from $R$ and, for the remaining sets, force index $n$ and decrease $k$. The construction terminates after 30 layers. Their first three values of $n$ are 126, 122 and 121.

## Weighted colex bounds

Set
$$
 245 w'_s=(\underbrace{245,\ldots,245}_{121},230,230,200,200,200,118,0)_s.
$$
For one block $B$ sampled from the raw colex law the following estimates hold.

1. For $0\le c_s\le1$,
$$
 \mathbb E_B\prod_{s\in B}c_s\le \exp\left(-.245\sum_s w'_s(1-c_s)\right).
$$
2. For $-1\le c_s\le1$ let $v_s=1$ through index 125, $v_{126}=118/245$ and $v_{127}=0$. Then
$$
 \left|\mathbb E_B\prod_{s\in B}c_s\right|\le
 (1+10^{-18})\exp\left(-.185\min_{\sigma=\pm1}\sum_s v_s(1-\sigma c_s)\right).
$$
3. The inclusion probabilities are bounded above by both $.246$ and $1.082\cdot .246 w'_s$.

For the first estimate use these 30 layers. Write $t,x,y,z,q$ for the losses $1-c_s$ summed on the consecutive groups of sizes $121,1,1,3,1$. Omitting shift 127 is exact. For a layer $(n,k)$ put
$$
 b_{nk}= (t-(121-n)_+)_+ + 1_{n\ge122}x + 1_{n=126}(y+z).
$$
The elementary symmetric product bound gives $e^{-kb_{nk}/n}$ for the free sites. When $n<122$, position 122 is forced and contributes at most $e^{-y}$. Thus, with $p_{nk}=2^{-98}\binom nk$, it suffices first to bound
$$
 \sum p_{nk} \exp\{.245t+.230(x+y)+.200z-k b_{nk}/n-1_{n<122}y\}\le1.
$$
Check $t=0,121$ and the breakpoints $121-n$ in this range, $x,y=0,1$ and $z=0,3$. Separate convexity on each resulting box proves the assertion. The first layer's contribution $A$ is at most $p_{126,31}<.882$ since $31/126>.245$. All other layers force position 126. Restoring its exact factor therefore gives at most $A+(1-q)(1-A)\le e^{-.118q}$. For the inclusion probabilities count the layers where a site is forced and add the free contributions $p_{nk}k/n$.

For the second estimate first take a deterministic list of signs. Flip all signs if needed so the first 126 contain $h\le63$ negatives. Let $b$ indicate a negative at 126 after the flip. Direct signed counting gives
$$
 \left|\mathbb E_B\prod_{s\in B}c_s\right|\le .617^h .763^b .
$$
To reproduce the count, put $K(n,k,j)=[z^k](1-z)^j(1+z)^{n-j}$. Process the layers in descending order of $n$. The signed sum of the current layer and all later layers after dropping already forced signs is $K(n,k,j)+c_n F$, where $j$ counts the negatives in $[0,n)$ and $F$ is the later signed sum with $c_n$ removed. For a prior interval $[0,m)$ with $h$ negatives, enumerate $j$ and bit $b_n$ subject to $0\le h-j-b_n<m-n$ and $0\le j\le n$. Take the smallest and largest of $K(n,k,j)+(-1)^{b_n} F$ using both previous extrema for $F$. At the first layer take $j=h$ and bit $b$ fixed. This recursion covers every deterministic sign list and the check uses exact integers.

For general factors introduce auxiliary independent signs of respective means $c_s$. Averaging their product on a fixed support gives the product of the means. These signs are only an algebraic device. Bound the conditional expression by the sum of the two orientations of the deterministic product estimate. For either orientation $\sigma$, taking expectations of $.617$ per rare sign on the first 126 and $.763$ at index 126 gives at most
$$
 \exp\left(-.1915\sum_s v_s(1-\sigma c_s)\right)
$$
since $.1185\ge .1915\cdot118/245$. Write $N=126+118/245$ and $L$ for the smaller oriented sum. The sum of both bounds multiplied by $e^{.185 L}$ is convex in $L\in[0,N]$. Its endpoints are $1+e^{-.383N}$ and $2e^{-.0065N}$, both at most $1+10^{-18}$. Across 30 independent blocks use the factor $1+10^{-12}$.

## Small input energy

For any $h\le6$ specified sites the probability of joint inclusion is at most $.246^h$. Within each block, exchanging a required position for a smaller unrequired one preserves or decreases colex rank. This injects the old favorable sets into the new ones, by swapping only if the smaller position was absent. Thus the initial $h$ positions maximize inclusion. Their favorable count is $\sum_{n,k\ge h}\binom{n-h}{k-h}$ over the layers, which both scripts check. Distinct blocks multiply.

For $U\le8250$ take any unit projection of the unwrapped two-site vector, with coefficients $a_j$. The exponential generating function of its moments is the expected product over selected sites of $\cosh(a_j t)$. Expand in $\cosh(a_j t)-1$. Coefficients are nonnegative and through degree 12 the terms involve at most six sites. The original inclusion bound $.246^h$ for $h\le6$ therefore bounds this expansion coefficient by coefficient through degree 12 by
$$
 \prod_j(1+.246(\cosh(a_jt)-1))
 \preceq \exp\left(\frac{.246U}{512}(\cosh(\sqrt{512}t)-1)\right).
$$
This uses $a_j^2\le512$ and $\sum_j a_j^2=U$. For the resulting even moment bounds $m_h$ of order $2h$, differentiation gives
$$
 m_0=1,\qquad m_h=.246U\sum_{j=1}^h\binom{2h-1}{2j-1}512^{j-1}m_{h-j}.
$$

Put $T_0=z_i^2+z_{i+64}^2$. Angular integration gives $\mathbb E T_0^h\le 4^h m_h/\binom{2h}h$ since the directional average of the $2h$th power equals $\binom{2h}h T_0^h/4^h$. Always $16|y(z)|\le |z|+8$, including wraps. Thus for $a=|y(z_i)|$, $b=|y(z_{i+64})|$ the squared radius $T_0$ is at least
$$
 H(a,b)=(16a-8)_+^2+(16b-8)_+^2.
$$
Multiply each radial moment bound by the largest ratio $(a^2+b^2-s)/H(a,b)^h$ on the 81 possible digit magnitude pairs with positive numerator. Use the smallest result, also allowing $\mathbb E J_i\le 1+4(.246)U/256$ by squaring the scalar inequality and using the second sign moment.

## One common loss at each rotation

Write $A_{bs}=x_{b,i-s}$, $B'_{bs}=x_{b,i+64-s}$ and $U=\sum_b\|x_b\|^2$. For $0\le i<64$ define
$$
 D_i=\sum_{b,s}(1-w'_s)(A_{bs}^2+{B'_{bs}}^2).
$$
Only seven consecutive shifts contribute. They touch distinct physical pairs in each block, so $0\le D_i\le U$. The absolute bound is $30\cdot512(537/245)<33668$. Under weights $w_i/112$, $w_i=2-1_{4\mid i}$, one has
$$
 \sum_{i<64} w_i D_i/112\le (3/80) U.
$$
Indeed every squared input coefficient is charged with a cyclic translate of the same seven weights. The largest weighted sum over the four residue classes is $1029/(245\cdot112)=3/80$.

## Mode bounds at each rotation

Write $c(t)=\cos(\pi t/128)$. The four characteristics in the product-to-sum expansion below use swapped frequencies and both relative signs. Conditional on the actual supports each is exactly a product of $c(kA_{bs}\pm lB'_{bs})$ over the selected sites or the variant with $k,l$ interchanged. This uses independence of the signs given the supports. No independence between the two output sites is needed.

The files `pair.txt` and `uni.txt` give $(k,l,a,b,d)$ with integer rates in millionths. For the first eight paired modes, $n=k+l\le4$, check directly for $|x|,|y|\le16$ that
$$
 .245[2-c(kx+ly)-c(ky-lx)]\ge a(x^2+y^2)/10^6.
$$
For $n<4$ also check $c(t)\ge\exp[-bt^2/(246000(k^2+l^2))]$ on $|t|\le16n$. Jensen over supports with the marginal inclusion bound $.246$ and the full-list identity then gives the lower bound $e^{-bU/10^6}$.

The packing map splits each block into 16 sectors by position modulo 16. In one sector the four physical pairs of entries 64 places apart are
$$
 (c_0,d_0),\quad(u+v,t-s),\quad(x+y,y-x),\quad(s+t,v-u)
$$
for eight logical entries $c_0,d_0,u,v,s,t,x,y$ of magnitude at most eight. Enlarge their integer domain to $[-8,8]$. Reflecting the second coordinate of all four pairs preserves this relaxed set by negating $d_0$ and interchanging $u,v$, $s,t$ and $x,y$. Swapping the frequencies has the same effect on the two losses of a pair as this reflection, up to their order. The coefficient checks below minimize the scores for the first and third pairs separately, and for the second and fourth jointly. These three minima add because the logical variable sets are disjoint. The second implementation uses that $(u+v,v-u)$ has components of equal parity with sum of magnitudes at most 16, a condition that is also sufficient.

We first consider `pair.txt` with $d=0$. At fixed $i$ the joint cosine expectation of
$$
 f_{kl}(z_i,z_{i+64})=\tfrac12\left(c(kz_i)c(lz_{i+64})+c(lz_i)c(kz_{i+64})\right)
$$
is bounded in magnitude by
$$
 A_i=\frac{1+10^{-12}}{2}
 \left(e^{-aU/10^6}+e^{-a(U-D_i)/10^6}\right).
$$
For $k+l\le4$ the prefactor $1+10^{-12}$ can be replaced by one. The lower bounds are $e^{-bU/10^6}$ for $k+l<4$, zero at four, and $-A_i$ otherwise. The positive lower bounds use Jensen as above.

To prove the magnitude bound, pair each of the four real characteristics with its quarter-turn. In one such pair the full shift list has cosine factors $c(kA_{bs}+l B'_{bs})$ and $c(k B'_{bs}-l A_{bs})$. Each list is the other rotated by 64 up to a harmless global sign of the argument. Let $L_1,L_2$ be their exponents in the weighted colex bounds, summed over the blocks. We prove
$$
 L_j\ge a(U-D_i)/10^6,\qquad
 L_1+L_2\ge a(2U-D_i)/10^6.
$$
Under these inequalities, the maximum of $e^{-L_1}+e^{-L_2}$ occurs at the two stated endpoints. This follows by reducing the sum to its lower bound and applying convexity. For $k+l\le4$, all factors are nonnegative and the first colex bound applies. Each full pair of losses is at least $a(x^2+y^2)/10^6$ after multiplication by $.245$, by the original check on physical pairs. Removing a fraction of one of the losses leaves at least the complementary fraction of that pair bound. In the sum of both characteristics the removed losses together account for precisely that fraction of one complete pair. This proves both inequalities.

For $k+l>4$, use the second colex bound. Fix one block and a sign $\sigma$. For a physical pair define
$$
 p=185000(1-\sigma c(kx+ly)),\qquad q=185000(1-\sigma c(ky-lx)).
$$
The full score is $p+q-a(x^2+y^2)$. Sum four scores in the physical sector described above, over the same relaxed integer digit range. The checkers verify a nonnegative sector total in the full case and with **any one** pair score replaced by $\min(p,q)$. The second check removes the omitted pair's energy from the required lower bound, just as in $U-D_i$. By linear interpolation this covers a fractional omission too. The signed colex weights $v_s$ omit one site completely and a fraction of one adjacent site. Their angular sectors are distinct, and $v_s\ge w'_s$. This proves the first inequality even with the minimizing sign chosen separately in each block.

For the second inequality, if the two minimizing signs agree within this block, the combined score of an affected sector is twice its ordinary score except that the omitted pair is counted once. Indeed the two orientations lose complementary factors from this one pair. The two checkers verify the nonnegativity of every such combined sector score, then interpolation again covers fractional omissions. Distinct sectors cover the two affected sites. If the signs disagree, the two unweighted sums with opposite signs would give exactly 256 units of loss because their full cosine sums agree. The omitted units cost less than eight. Since $185000(256-8)\ge 2\cdot1400\cdot14336$, all the rates in the file are covered. Summing over the blocks proves the claim. Swapping frequencies or changing their relative sign is covered by reflecting the second component in the relaxed sector as before.

The other pair entries in `pair.txt` have $l=0$, $d=11662$. Here we instead use
$$
 A_i=(1+10^{-12})\exp(-a(U-d)_+/10^6).
$$
For a full sector use the same score as before. For one completely omitted site replace the affected pair score by $\min(p,q)-a(x^2+y^2)$, and check that the entire sector score is at least $-256a$. The full and partial omissions are in distinct sectors. Thus the possible loss of the exponent expressed as input energy is at most $30\cdot256(1+127/245)<11662$. This pointwise estimate allows all the high scalar frequencies to be used with the pair test.

### A fallback for individual sites

For a single scalar output $z_i$ put $T=\sum w'_s A_{bs}^2$, summed over all blocks and shifts. For each mode $(k,0,a,b,0)$ of `uni.txt` the scalar expectation of $c(kz_i)$ lies in $[-A,A]$, where $A=(1+10^{-12})e^{-aT/10^6}$ and the prefactor may be dropped through $k=4$. The positive case $k\le4$ follows from the first support inequality and $245000(1-c(kx))\ge a x^2$. For $k\ge5$ apply the signed support bound and the same sector certificate. Replace the omitted site's pair score by $\min(p-a x^2,q-a y^2)$, which covers retaining either coordinate alone. The numerical check proves the resulting sector score is nonnegative. Interpolation covers the partial omission and $v_s\ge w'_s$. For $k<4$, Jensen with item 3 of the support estimates gives the lower bound $e^{-1.082 b T/10^6}$. At four the lower bound is zero.

Use these intervals to price $(2y(z_i)^2-s)_+$, where $y$ is the carried digit. Average over the positive and negative residues with the same absolute value, using symmetry of all 930 signs together. On $0\le x\le128$, subtract the candidate cosine polynomial and take the largest residual as its intercept. For each energy interval of width 50 take the maximum possible contribution of the polynomial using the left endpoint for upper magnitudes and the right endpoint for positive lower bounds. The endpoints of the five ranges are $0,6000,12000,20000,50000,430250$. Maximize over them. This produces the scalar caps $C_s$ in `law.log`, in millionths. Jensen gives the same bound on the pair hinge $(J_i-s)_+$ at every individual rotation, including the exceptional rotations with high loss.

## Interpolating the conditional costs

For $U\ge8250$ put $d_i=D_i/U$. For one threshold and range in the following table the paired certificate chooses $r$ and a vector of coefficients. It uses the indicated initial segment of `pair.txt`.

| Left | Right | $r$ | Modes |
|---:|---:|---:|---:|
| 8250 | 15000 | .650 | 71 |
| 15000 | 24000 | .700 | 71 |
| 24000 | 38000 | .770 | 83 |
| 38000 | 54000 | .820 | 115 |
| 54000 | 80000 | .630 | 115 |
| 80000 | 430250 | .425 | 115 |

Write $G(t)=y(t)^2$. For the coefficient vector $u$ in real units take the maximum over $0\le y\le x\le128$ of
$$
 \tfrac12\big[(G(x)+G(y)-s)_++(G(-x)+G(-y)-s)_+\big]
 -\sum_{kl} u_{kl} f_{kl}(x,y).
$$
The symbols $x,y$ in this formula are absolute centered residues modulo 256. Global sign symmetry allows averaging the two opposite signs. At each nonnegative representative the positive input's carried square is at least the negative input's, including every carry endpoint. Aligning the two larger squares can only increase the sum of hinges, since the arguments have fixed sum and the larger argument increases. All modes are invariant under the individual sign flips and swapping the two residues. This justifies the intercept without any assumption of independent output signs.

The two endpoints of the polynomial's cost are evaluated at $d_i=0,r$. At either point use the maximum over input energies in the range, subdivided into widths 250. The upper magnitudes are decreasing in $U$ and so use the left endpoint. Use the right endpoint for the positive lower bounds.

At fixed $U$ the cost estimate from each mode is convex in $d_i$. Nonnegative coefficients use sums of exponentials. Negative coefficients use a constant lower bound independent of $d_i$ through $k+l=4$, then the negative magnitude bound. In particular no simultaneous attainment of the extreme characteristics is assumed. Let $h_0,h_1$ denote the resulting two upper bounds including the intercept, with $h_0\le h_1$. For the first four ranges replace $h_1$ by $\max(h_1,C_s/10^6)$. In the last two ranges $D_i\le33668\le rU$, so the fallback is unnecessary. By the chord on $[0,r]$ and the scalar estimate if $d_i>r$,
$$
 \mathbb E_m (J_i-s)_+\le h_0+(h_1-h_0)d_i/r.
$$
Averaging over $i$ replaces $d_i$ by $3/80$ in this upper bound, and we may take the minimum with $C_s/10^6$. This is the application of the accepted `PooledCost.DigitLaw.capped_chord` in `Pool.RotationEnvelope` with the weights $w_i/112$ and the displayed two bounds. Its hypotheses are a positive $r$, ordered endpoints, a mean bound on the loss, the chord through $r$ and a cap above $r$.

Use the best of the six directional moments and the elementary mean bound when $U\le8250$, as proved above. Maximize the estimate over this and the six larger ranges. The original Jensen comparison over the two channels and the site weights gives the claimed $b_s$. This argument conditions on the full entering cells, with no special classes removed.

## Arithmetic checks

[verify.py](verify.py) and [check.py](check.py) run from this directory. Both read the integer coefficients and verify the [hinge ceilings](hinges.txt). They use different trigonometric and exponential enclosures. In [dyadic.py](dyadic.py) the lower and upper versions of the positive half-angle square root round outward at scale $10^{42}$, starting from exact endpoint cosines. Reflection reverses the endpoints when the sign changes. Comparing each of the 256 lookup values at scale $10^{28}$ to both endpoints gives an error of at most 5.408 final units. This is below the eight-unit allowance and does not require a contraction bound for the square root near zero. See [the first log](verify.log) and [the independent log](check.log).
