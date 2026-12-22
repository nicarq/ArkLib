# A binary window on one side of every column

Use the [layout](README.md#law-and-geometry) and the [active B0 reduction](setup.md#each-active-b0-reduction). This calculation is valid separately on any fixed nonzero root, active slice $b$ and passing pre-setup L0 draw. See `bit_gain.py` for complete windows and `extension.py` for the improvement using partial overlaps.

## Where the bits occur

For $t=0,\ldots,31$, S1 row 109, column $c=152+\lfloor(6+b)/8\rfloor+t$ has at offset $256a$, $a=(6+b)\bmod8$, the negatives of bit $t$ of all 256 words of the negated reduced B0 product. The L1 low source channels $p=(48c+k)\bmod1024$ for $k=0,\ldots,15$ are all distinct modulo 512 over these choices. Thus there is one in every physical low pair. See `PooledCost.FZeroWindow.every_column` and `PooledCost.FZeroWindow.in_plane`.

Fix a scalar output and frequency $h=1,\ldots,8$ on the 16-cycle. Drop other L2 block factors by modulus at fixed S2. Freeze the support of the relevant L2 block. After averaging its signs the absolute conditional factor is
$$
 F=\prod_{i\in S}|\cos(\pi h x_i/8)|,
$$
where $S$ consists of the 31 physical sites selected by the support, with a shift and possible reflection. $x$ is the **packed** L1 low source cell. Integer convolution before taking the low residue gives the same phases. This is essential when comparing two assignments. At this point no unrelated setup inputs have been redrawn.

For $g=0,\ldots,8$ the L1 mask shift $s_g=(8k-16a-g)\bmod128$ in row 109 reads the bit at index $16(g+u)+\ell$ when applied to time $u=0,\ldots,7$ and lane $\ell$. There can be a fixed wrap sign. Also consider $g=-1,-2,-3$ or $g=9,10,11$. They read the same plane on those times $u$ with $0\le g+u\le15$. The interior nine shifts are used for support exchanges. The extended shifts will be used only for sign variations.

## Off-diagonal bound with arbitrary offsets

Compare two choices on a **fixed L1 support**, differing only in signs at some of these shifts. Let $d,e$ be the largest left and right depths among the differences, zero if none on that side. The common clean times are $d\le u<8-e$, of width $w=8-d-e$. Before packing, the difference there is twice an integer vector $v$, modulo 16, whose entries are signed combinations of the bit plane. In each lane the map from the 16 bits to the $w$ entries of $v$ has full rank modulo two. In increasing time order, the smallest differing $g$ gives a distinct leading position in each row. Modulo two the wrap signs do not matter. Different lanes use disjoint bits. Thus on the full binary comparison grid, the parities of $v$ in this window are jointly independent and fair.

If the supports instead differ within the nine interior shifts, and all varied signs are also in the interior, the difference is $v$ with width eight. Some differing coefficient is odd. Choosing the smallest odd index yields the same parity argument even with even coefficients present.

For two factors of $F$ at the same physical site use
$$
 |\cos A\cos B|\le(1+|\cos(A-B)|)/2 .
$$
Any offset, including one dependent on the same bits elsewhere, disappears. For a sign difference and odd $h$, set $r=0.853554$ and $t=1/2$. On a physical difference divided by two equal to $z$, the right side is at most $r$ if $z$ is odd, $t$ if $z=2\bmod4$, and one otherwise. Call this the odd case. For $h=2,6$ the corresponding bounds are $r=1/2,t=1$, the even case. A support difference at $h=2,6$ gives the odd case, and a support difference at $h=4$ gives the even case. At $h=8$ use the trivial bound. The binary comparison is applied **only to the difference test**, after eliminating all offsets. It does not assume the actual low input is a grid sample.

## Accounting for the packing pairs

On the clean interval retain $c_0=4w$ physical singleton positions and $c_1=12(w-4)_+$ complete physical pairs, dropping sites with a required logical coordinate outside the interval. The count follows since the two times in each logical pair differ by four. The following three coefficients use only the independent logical parities on the grid.
$$
 u_0=(1+r)/2,\quad
 v_0=(3+4r+t)/4,\quad
 p_0=(1+2r^2+t)/4.
$$
For a singleton or just one site of a pair use $u_0$. In a complete pair, if both logical parities are even use one for each output. If they differ both outputs are odd. If they are both odd the two outputs are 0 and 2 modulo four in some order. Therefore $v_0$ bounds the expected sum of the two factors and $p_0$ their expected product. In a selection with just one free member of a pair the single-site bound follows from its fair parity.

Within each **actual** L2 colex layer $(n,k')$, drop the forced factors. Among the $n$ free sites keep
$$
 s=\max(0,c_0+2c_1-(128-n))
$$
of the retained clean sites, which is valid under any translation or reflection. If $b'$ of the pairs survive complete, the unnormalized sum over the layer is at most
$$
 [X^{k'}](1+X)^{n-s}(1+u_0 X)^{s-2b'}(1+v_0 X+p_0X^2)^{b'}.
$$
To justify multiplying these comparisons, fix the counts selected per pair first and sum over the choices within each complete pair. The bound on each such symmetric sum is then a function of that pair's parity bits alone. Distinct pairs and singletons use disjoint parity bits. The odd case has $v_0\le2u_0$, $p_0\le u_0^2$ and uses the least possible $b'=\max(0,s-c_0-c_1)$. The even case has both inequalities reversed and uses $b'=\min(c_1,\lfloor s/2\rfloor)$. Small layers can be charged by their full size. The complete-window code also allows the sum over **all** size-31 subsets divided by the original $2^{98}$, since the summands are nonnegative.

Sum these coefficients and divide by $2^{98}$. Denote the resulting pair bounds before grid density by $B_o(w),B_e(w)$. At width eight they are at most 0.019843376866 and 0.000191751754. At width seven they are at most 0.053494670437 and 0.002599018511. No estimate assumes uniform rotation of the colex law.

## Turning products into a first moment

For a family of $N$ equiprobable assignments write $F_i\in[0,1]$ for the corresponding products on the same remaining randomness. If $\mathbb E\sum_{i\ne j}F_iF_j\le N C$, then for any positive integer $m$
$$
 \mathbb E\frac{\sum F_i}N\le \frac{m+1}{2N}+\frac{C}{2m}. \tag{1}
$$
This is `PooledCost.PairOrbit.total`. Its pointwise content follows by independently rounding each $F_i$ to a bit with that mean, then using $(J-m)(J-m-1)\ge0$ on the integer sum $J$. The rounding is only an inequality. For $C=(N-1)B$ let $P(N,B)$ be the best of these bounds and 1. For the true good B0 submeasure, put all $F_i$ equal to zero off its own good event. The pair bounds cost a density $\rho^{256}$ with $\rho=2^{32}/q$. Charging that density also on the nonnegative first term of (1) is conservative. The discarded exceptional mass $2^{-12000}$ is added to the energy at the end.

Fix an L1 layer and the choices outside the nine interior shifts. Suppose $t'$ of the nine are free, $f$ forced and $j$ chosen from the free ones. Put $M=2^{f+j}$ and $N=\binom{t'}j$. The following are the complete-window bounds on the mean of $F$.
* For odd $h$ vary the signs, giving $P(M,B_o(8))$.
* For $h=2,6$ take the smaller of $P(M,B_e(8))$ and $P(MN,B_o(8))$. The latter includes support exchanges. Two distinct assignments at the same support cost the smaller even bound.
* For $h=4$ use $P(N,B_e(8))$, varying support while assigning a common ordered list of signs to the selected free shifts. For $h=8$ use one.

In the improved calculation additionally fix the six exterior support bits and allow their signs to vary. At the fixed support choose any initial segments $A,B$ of the present left and right depths, increasing from the center. Keep the $i=f+j$ interior signs. This sign family has size $N'=2^{i+|A|+|B|}$. For each assignment, differing sign subsets whose largest left depth is $d$ have multiplicity $m_A(d)=2^{\#\{h\in A:h<d\}}$ for $d\in A$ and $m_A(0)=1$. Define $m_B$ likewise. Thus (1) applies with
$$
 C=2^i\sum_{d,e}m_A(d)m_B(e)B_*(8-d-e)-B_*(8),
$$
where sums include 0 and the final subtraction removes the identical assignment. Use the odd or even kernel as appropriate. Minimize among these valid estimates and the earlier estimates separately within each L1 layer, exterior support pattern and interior count. The interior support and sign comparison that varies both is still valid after fixing the exterior pattern.

`extension.py` counts those patterns exactly. With $a'$ free exterior sites and $s'$ selected among them, an individual free exterior pattern and $j$ interior choices have multiplicity
$$
 \binom{t'}j\binom{n-t'-a'}{k'-j-s'}.
$$
The replay checks that these sum to the full layer size, including the forced positions. It then multiplies the bounds by $\rho^{256}$, and sums the 16-cycle Fourier coefficients against the bounds for $\{1,3,5,7\}$, $\{2,6\}$, $\{4\}$ and $\{8\}$. The output scalar estimate is uniform in its index. Multiply by 224 and add $14336\cdot 2^{-12000}$. All reported gains are rounded down.

| $k-2a\bmod16$ | Low mean upper | Gain |
|---|---:|---:|
| 0 | 7738 | 6598 |
| 1 | 7439 | 6897 |
| 2 through 14 | 7309 | 7027 |
| 15 | 7318 | 7018 |

These positions run through all sixteen values in each group. The average gain is 6991.5. The weaker calculation without any partial windows gives 6485.125. This is a statement about an **averaged** scalar character with the actual offsets. It does not give independent output digits or a tail bound for a sum.
