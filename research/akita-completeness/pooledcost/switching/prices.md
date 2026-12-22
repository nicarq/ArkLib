# Simultaneous lower bounds on the score

Fix the values before the fresh point as in [the probability calculation](README.md#conditioning-on-the-shared-point). Work on a good prefix and take $p\ge2^{-39}$. All eight rows below use the **same** p. Each row supplies
$$
     v+k\log p\le X^\dagger+fG_c .
$$

| Row | T | Rate 0 | Rate 1 | f | c | v rounded down | k rounded up |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 5982 | 160 | 415 | 250000000 | 750 | 5844.452421 | 130.811467 |
| 1 | 6000 | 135 | 375 | 24000000 | 750 | 5769.159148 | 150.810242 |
| 2 | 5677 | 120 | 340 | 2400000 | 750 | 5408.404046 | 159.035164 |
| 3 | 5633 | 85 | 275 | 960000 | 750 | 5245.882998 | 210.851519 |
| 4 | 5712 | 50 | 190 | 800000 | 750 | 5250.040798 | 341.985638 |
| 5 | 5577 | 30 | 60 | 480000 | 750 | 5089.226722 | 727.562257 |
| 6 | 5238 | 120 | 330 | 1200000 | 950 | 5023.635683 | 148.560344 |
| 7 | 5794 | 30 | 60 | 1200000 | 950 | 5230.345210 | 755.871565 |

## A separate column price for each source

Use [the two designated cases](../rotations/grid.md) simultaneously on physical row 9. Slots 4,608–5,119 hold images 162–225 from blocks 16–22. Thus every column has one such plane, and a structural zero removes exactly its contribution from the possible energy range. For a live source use the checked [sampling table](../population/sampling.md) at the upper energy knot. Its maximum with the earlier shifted zero price is harmless on a live fiber. For a structural zero use the [ordinary table](../balanced/rounding.md) at the actual energy knot. The surcharge $z_j$ enters only the score.

In band i let $B_i=224$ on bands 1 and 2 and zero otherwise. On a pass set $n=L_j+M_j+H_j$, $s=S_j$, and $u=\lceil(n+B_i+s)/50\rceil$. Use the selected table directly at u on nonopening columns. Each entry bounds the cost up to that energy, without any monotonicity requirement on the live table. For $u>2850$ we can use 513 since 512 already covers an entire attempt.

For bands 0 and 1 apply [the opening calculation](../directscore/columns.md#one-price-per-energy-knot). Keep the guide for structural zeros as there. In the live case form the same increasing convex majorant of the live table in billionths. During the recursion at $2250<u\le2451$ include one more lower constraint, the line from the guide at 2250 to the ordinary price at 2451, with slope rounded up to the next integer. [The script](switch_prices.py) verifies both guides at all knots. If G is the guide, the tick function
$$
         X(E)=L\,G((E+49)/50)/10^9,\qquad L=16384
$$
uses linear interpolation. At integer energy E the argument is at least $\lceil E/50\rceil$, so the function dominates the table there by monotonicity of G.


Use $N_i=\lceil100L/\mathrm{Rate}_i\rceil$, $\beta=1+1/N_i$ on each opening band. At all $u\le2363$ the tick price at $50u+O_j$ lies in $[0,450L]$, where $O_j$ is the actual opening energy. On the auxiliary grid with $U_*=56\sum_{a=1}^4 d_a^2$ for four independent uniform digits in $[-8,7]$, the script finds an integer C satisfying
$$
 (2^{32}/Q)^4(\mathbb E_{\rm grid}\beta^{\lceil X(50u+U_*)\rceil-C})^8\le1,
 \qquad Q=2^{32}-99 .
$$
Round $(C+2)/L$ up to billionths to obtain $y_j$. At a larger knot retain a surrogate at zero in the same eight-column block, paying 512 extra. The surrogate costs at most one, so $y_j=513$ suffices.

These increasing convex guides use one rate per block of eight. The [four-word comparison](../../fourword/README.md) applies to the hinge of their sum. The [logarithmic shift](../directscore/columns.md#a-logarithm-of-the-actual-point-mean) applies unchanged since $9(8\cdot450L+N_i)/(2Q^2)\le8\cdot 2^{-39}$. With $y_j$ on nonopening columns taken directly as above in ordinary units we obtain
$$
 \mathbb E_{\rm point}Wq\le p(\langle y_j\rangle-\gamma\log p),
 \qquad \gamma=\frac{80(N_0+1)+160(N_1+1)}{512\cdot8L}.
$$

## Minimizing over the integer energies

At fixed row define $C_f(d)$ by [merging increments](../directscore/columns.md#comparing-the-prices-with-a-polynomial) of $R(t/800)$ and $f(t/10000)^4$ from zero. This gives the least sum at nonnegative integer arguments totaling d. The two positive displacements of $L_j+M_j$ above 19,264 and $H_j$ above c have total at least
$$
 d=(50u-49-B_i-s-19264-c)_+ .
$$
For each band i take the minimum $\ell_i$ of $P_i(r_j)+C_f(d)-T y_j$ over both source cases, all feasible u and
$$
 \max(0,50u-49-B_i-86016)\le s\le
 \min(14336(m_i-\delta),50u-B_i).
$$
Here $\delta=1$ for a structural zero and zero otherwise. The image term uses the corresponding surcharge and clamp. Its differences are nonnegative and increasing by enumeration. The merged cost has increasing differences too, including where d reaches zero. Hence testing the two neighbors of a minimum at each knot suffices, using only available neighbors at the ends. [The log](switch_prices.log) gives the downward-rounded minima for 188,160 knot cases across rows, bands and sources.

Writing $\bar\ell$ for the column average of these band minima gives
$$
      T p\,p^{1/4096}\le T\mathbb E_{\rm point}Wq
       \le p(X^\dagger+fG_c-\bar\ell-T\gamma\log p).
$$
The first inequality uses [the weighted power comparison](../pool/modules/RetryEntropy.lean) with $0\le W\le q^{4096}$. Use $p^{1/4096}\ge1+\log p/4096$ and set $v=T+\bar\ell$, $k=T(\gamma+1/4096)$. Upward rounding of k preserves the bound since $\log p\le0$.
