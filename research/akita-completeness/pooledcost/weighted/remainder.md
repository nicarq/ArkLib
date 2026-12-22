# Keeping the exact low and middle remainder

[The weighted signed test](README.md) also has an option using the actual weighted norm $r_j$ of the lower two planes on the two channels supplying the high pair. Both signed polynomial choices still exceed the proposed upper limits on the same periodic families, with the original guards and 73,231 bytes. The bounds in this note are on the comparison statistic only.

| Energy and moment arguments | $\Pr[T_\mathrm{raw}>1480]$ | $\mathbb E(T_\mathrm{raw}-1480)_+$ |
|---|---:|---:|
| The two tabulated triples | $>0.15$ | $>292$ |
| Actual high input energy or a larger bound, nonnegative moment arguments | $>0.023$ | $>30$ |

Use the variables and prefix event $G$ of [the signed calculation](README.md). On the same draw, even through the residue extension, write $L=L_{j-2}$ and $M=M_{j-1}$. The reverse triangle inequality gives
$$
 r_j\ge (16\sqrt M-\sqrt L)_+.
$$
This also bounds the sum of the two norms from below.

## The two tabulated triples

Use the lower price calculation with $u=694488$, $h=7300$, $c=252618$, $b_0=1030$, $K=150000$ and
$$
 Q(X)=62900+105500X-32200X^2 .
$$
Here $X=(Y_j-19264)/1000$. Both low cells together have energy at most $28672<170^2$. At each $0\le x\le9632$ check $g_*(Z((16\sqrt x-170)_+))\le c+H(x)$, extending by monotonicity. Thus the loss is at most $H(M)$ with mean below 3863. The same two band-3 tariff intervals give $Q(X)\le K$ and $Q(X)-H(M)\le f_j$. The first two moments give $\langle Q\rangle\ge30000$.

## Using the actual high input energy

Here use the second polynomial and its constants from [the last 240 columns](README.md#a-lower-price-on-the-last-240-columns), except that the reference energy for this calculation is $u=148000$. Check $g_*(Z((16\sqrt x-100)_+))\le c+H(x)$ as before. We pay for both substitutions.

First, for $h=6900$, the upper envelope $g_*(\max(0,Z(r)))$ has absolute slopes in energy and remainder at most 0.21 and 163 on the nonnegative domain. Indeed the largest argument of $g_*$ is $3\cdot65536h/126976000$, and its derivative is increasing there. The respective inner slope bounds are $3\cdot54.408/126976000$ and $6\cdot256\sqrt h/126976000$. Replacing any negative argument by zero only increases the upper bound on the penalty at its clipped argument. Since $(\sqrt L-100)_+\le(L-9632)_+/200$, the extra cost is at most
$$
 J_j=0.21(148000-U_j)_+ + (163/200)(L-9632)_+ .
$$
For the second term use $\langle(L-9632)_+\rangle\le372$ from the separate absolute first-moment bound and second moment in [the signed calculation](README.md#what-is-needed-from-the-earlier-results).

The high pair contains 60 input cells with indices $p+512k$ for $p=171(j-2)\bmod512$ and $0\le k<60$. Keep the 26 T1 cells in rows 0–59 and 65–108, and the eight low L1 cells. The centered energy of each has second norm at most 398 on $G$. For T1 use the 128-digit comparison with grid variance 157352. For low L1 use the same 44-slot comparison as for [the first moment](README.md#a-first-moment-from-sixteen-mask-blocks). The centered energy is a sum of logical centered squares with total weight 224. Each centered square has Fourier mass at most $16\cdot42.5=680$, so the error in the square is bounded by $(224\cdot680)^2 2^{-96}$. Drop unrelated indicators on this nonnegative square before comparing.

If $A$ is the sum of these 34 centered energies, $U_j\ge34\cdot4816+A$ and $\langle A^2\rangle\le(34\cdot398)^2$. Apply $(x-t)_+\le x^2/(4t)$ at $x=-A$ and $t=34\cdot4816-148000$. Consequently $\langle J_j\rangle<1000$. Take minorant $Q(X)-J_j$ and loss $H(M)$, with $K=440000$ and $b_0=400$. The reduced minorant has integral at least $23914-1000=22914$.

[remainder.py](remainder.py) checks the placements, slopes, two price comparisons and arithmetic. [QuoteMoments.lean](../pool/modules/QuoteMoments.lean) derives the three polynomial means under `Moments` and the two probability and excess bounds under `Fits`. As in the main calculation, those physical inputs use the written comparisons.
