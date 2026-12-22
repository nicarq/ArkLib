# Sparse physical layouts

Take the experiment and notation from [the report](README.md). All prior comparisons cited below are written hypotheses of this calculation. The only quantities being bounded are conditional means and the integral of the original response.

## Which addresses can be occupied

The zero root has zero charge by `zerorow/README.md`. For another root fix any active row $i$. Use `pooledcost/coupled/README.md`, its `side/overlap.md` and `shifts/argument.md` for live rows. Through row 108 mark rows with a nonzero fixed Z0 or E0 entry or any slot from an active T0 row. Unmarked rows vanish. Compute this set from the request and raw L0 coins before setup integration. By the one-column cancellation estimate in `pooledcost/activation.md`, a passing L0 response supplies a live row except on raw mass $2^{-128}$.

For at least two distinct residues modulo four use the existing estimate throughout. On this part [the replay](sharp_base.py) checks all 13,824 old layouts and gives
$$
 \sum_j v_j\le153524357395,\qquad \sum_j a_j\ge-7813954196.
$$
Here $v_j$ prices a complete column after subtracting $8W_j$, and $a_j$ is the minimum of its pointwise price over parity counts. The integration below explains this subtraction.

Now suppose just one residue modulo four is present. Use $s=1$ if exactly one residue modulo eight occurs and $s=2$ if both occur. Write $m_0=8/s$ and denote the shared residue modulo $m_0$ by $r$. Pick one live row in each occupied residue modulo eight, by a deterministic rule. If all eight B0 slices are active, $s=2$. In fact, in each of the first seven active slices choose a row $i'$ there. Its start $\lfloor(16768+11i')/256\rfloor$ is at most 108. The sets of possible starts modulo eight in those seven slices have empty intersection. This finite test is repeated in [the second calculation](check_sharp.py).

As in `pooledcost/coupled/side/overlap.md`, mark the 176 physical low channels of $48((16768+11i+u)\bmod256)+k$ modulo 1024 for $0\le u<11$ and $0\le k<16$. Add the 128 channels starting at $15808+128r'$ for each chosen live row $r'$, taking T0 on overlap. Each low column $j$ uses the two channels at $171j\bmod512$ and its translate by 512. Each column has the F0 side from `pooledcost/coupled/side/digits.md`. Taken together those sides are the 16-channel groups at $3c\bmod64$ for 32 consecutive $c$ starting at 152 or 153. The all-eight case uses 153. Give a marked side the marked estimate. On the F0 side if unmarked use the parity estimate. Give any other unmarked side the deterministic maximum 14,336.

## Counting the high input

The high pair of column $j$ reads the 60 packed S2 cells at $z=p+512k$ where $p=171(j-2)\bmod512$ and $0\le k<60$. In addition to $s$, keep two flags
$$
 w=[\lfloor (p+64)/128\rfloor\equiv r\pmod4],\qquad
 t=[\lfloor p/32\rfloor\equiv r\pmod{m_0}].
$$
The first detects a through-108 live T1 window in the pair and the second a through-108 E1 row in the allowed residue. Both are upper tests. Keep row 109 in all cases.

Use the energy and autocorrelation norm comparisons of `pooledcost/coupled/cutoffs.md`, `highcost/high.md`, `mixedcost/README.md` and `fourword/residual/envelope.md`. The two ceilings per ordinary cell are $(14336,103000)$. On slots before 12288 with $\lfloor z/16\rfloor\equiv2\pmod3$ use $(224a^2,1792a^2)$ for $a=3$ at $s=1$ or $a=4$ at $s=2$. For the new case $s=1$, at most fifteen S1 rows can contribute, including row 109. Given the supports, each L1 scalar is a sum of at most $15\cdot31$ independent signs at weights of magnitude at most four. A high magnitude exceeding three on a pass requires a scalar magnitude at least $4\cdot256-8\cdot16-8=888$. Thus charge at most
$$
 2\cdot524288\exp(-888^2/(2\cdot15\cdot31\cdot16))<11\cdot10^{-18}
$$
over the raw law. This is within the old worst conditional allowance, using the first 130 positive Taylor terms to lower-bound the exponential in the denominator. The comparison is available for each fixed early choice, so the maximum suffices.

At $12288\le z<15808$, discard only cells with row $\lfloor(z-12288)/32\rfloor$ below 109 outside the allowed residue. At $15808\le z<29696$ retain $(8200,38000)$ on allowed rows $\lfloor(z-15808)/128\rfloor$ and zero elsewhere, paying the original T1 tails. For $x=z-29696\ge0$ use $(224,1792)$ on $[432,752)$ and $[768,832)$, zero on $[840,1024)$ and the ordinary pair otherwise.

For the two sums $U_0,R_0$ use the maxima in each class. Then the high energy is bounded by $h+X$ with $X$ centered, conditional second norm at most $b$ and fourth norm at most $k$, where the existing comparison gives
$$
 h=296+\lceil0.001286U_0\rceil,\quad
 b=\left\lceil\tfrac{189}{155}\sqrt{(0.00014R_0)^2+121}\right\rceil,\quad
 k=\left\lceil\tfrac{189}{155}(1.774\cdot0.00014R_0+11)\right\rceil.
$$

| $s$ | $w$ | $t$ | $U_0$ | $R_0$ | $h$ | $b$ | $k$ |
|---|---|---|---:|---:|---:|---:|---:|
|1|0|0|274176|1983024|649|339|614|
|1|0|1|374528|2704024|778|462|833|
|1|1|0|388976|2515024|797|430|776|
|1|1|1|475216|3134816|908|536|963|
|2|0|0|286720|2083376|665|356|645|
|2|0|1|387072|2804376|794|479|863|
|2|1|0|508120|3109376|950|531|956|
|2|1|1|594360|3729168|1061|637|1143|

## Conditional prices

Retain the actual shared masks, low and carried-middle extensions and zero high energy on a failed decomposition. There are four inputs to a price.

1. At a good prefix a marked low side has mean at most 4820 and variance at most $425^2$. Use `lowcost/low_charge.md` equation (1), `pooledcost/slots.md`, the second half of row 108 comparison in `pooledcost/coupled/side/overlap.md`, and the precise two raw norm bounds in `pooledcost/coupled/README.md`. There are still at most 176 T0 sources and 512 T1 sources.
2. On the F0 side use all nine conditional hinge bounds of `pooledcost/coupled/side/conditional.md` at the exact number $N$ of odd packed inputs. They apply before the prospective masks. The packed output uses total weight 224. The three classes are one through seven slices off the edge, all eight slices, and one through seven slices on the edge at $j=384+3u$, $0\le u<16$.
3. For the carried-middle pair use `pooledcost/coupled/middle/README.md` and its 33 hinge bounds, including the zero endpoint. They permit arbitrary inputs and a single shared mask set.
4. Use the high profile just derived.

For an event of prospective mask probability $v$, a hinge bound $\mathbb E(Z-a)_+\le b'$ bounds $\int_{\rm event}Z$ by $av+b'$. Use the centered second and fourth moment lines of `pooledcost/coupled/README.md` and accepted `EventPlanes.second` and `fourth`. The table of lines gives a concave upper envelope for each event integral by taking the minimum. Read its decreasing slopes on $[0,1]$, rounding breakpoints up as in `curves.py` to extend the larger slope. Place every slope function on the same interval. For the true sum take the event that it exceeds any threshold and integrate each slope on the initial interval of that event's mass. Subtracting threshold times mass bounds the true hinge by the hinge integral of the summed slopes. Hence every increasing convex polygonal price is covered, as in accepted `AlignedEnergy.hinge` and `AlignedEnergy.price`. There is no independence assumption.

Use the exact price procedure of `pooledcost/coupled/quote.py`, with the new profiles and one count $N$ at a time. For image total $u$ in a column of multiplicity $l$, let $e=\lfloor u/l\rfloor$. Use $u\le l(e+1)-1$ and $W_j\ge l(p_i(e)-1)$ from the verified convex minorant. The opening comparison is the four-word argument in `fourword/residual/README.md`, `pointcost/all_openings.md` and `FourWord.Physical.actual`. Apply it first at fixed masks to the increasing convex guide obtained by extending the ascending rejection prices with nondecreasing slopes and shifting integer energy by 49 before division by 50. The first two bands use the independent four-digit grid only in this comparison with its density and $9/(2q^2)$ error. Apply the slope comparison to the resulting convex guide. The arithmetic uses upper chords on a 50-unit energy grid and 64-unit steps in $e$ and maximizes after subtracting $8l(p_i(e)-1)$ over all 14,337 image bins. Chords cover the unrounded convex functions. Thus at the prefix the conditional expected price of the enabled column is at most $8W_j+f_j(N)$, even when the chosen image bin depends on the parity.

Set $a_j=\min_N f_j(N)$. For a variable price, `certificate.json` supplies integers $c_0,\ldots,c_{12}$ with $c_i\ge0$ for $i>0$. For every integer $0\le N\le128$ check
$$
 f_j(N)\le 10^{-9}\sum_i c_i ((64-N)/64)^i.
$$
Use the twelve span moment ceilings in `pooledcost/coupled/side/spancount.py` justified in `conditional.md` on its full raw extension for fixed passing L0 coins. Subtract $a_j$ before dropping stops. The polynomial minus $a_j$ is nonnegative everywhere and the positive-degree coefficients are nonnegative. This is the restriction argument of accepted `ColexOffset.restricted_power`. Take $v_j$ to be the ceiling of the polynomial with the moments substituted. A constant price has $v_j=a_j$.

## Integration

The largest sums of $v_j$ in the new layouts are 148171511202 with one residue modulo eight and fewer than eight slices, 146361760135 with both residues and fewer than eight slices, and 154111910501 with both residues and all eight slices. The last bound occurs in the enlarged layout set at residue 3, $i\bmod64=8$ and first F0 slot 153. No realizability of this maximizing layout is needed. The minimum sum of $a_j$ is bounded below by $a_*=-7813954196$ throughout. See [the primary arithmetic](sharp.log), [independent calculation](independent.log) and [other residues](prior.log).

On good prefixes use $e_*=\sum_j f_j(N)-a_*$ and on exceptions $e_*=S-a_*$. Both are nonnegative. Then
$$
 \mathbb E_m Y\le8V+a_*+e_*.
$$
At the fixed earlier coins, the sum of $a_j$ minus $a_*$ is nonnegative. Bound the integral of each $f_j-a_j$ by $v_j-a_j$ on its own raw extension and use mass at most one on the remaining constant. Thus integration over good raw histories costs at most $154111910501-a_*$. Apply the original first-success comparison sharpened to 1.000421 by `pooledcost/guards.md` on nonnegative costs only. The exception mass $123016351/10^{12}$ in `pooledcost/coupled/transfer.py` includes activation, projection, marked moments, sparse overflow, T1 energy and spectral tails and opening exceptions. The new sparse overflow is within that same maximum. Hence
$$
 \int e_*\le 1.000421(154111910501-a_*)+(S-a_*)\,123016351/10^{12}
 \le 162057981102.
$$

Use accepted `PooledColumns.proposal_line` with chord factor $1/2$, slope eight, knee $K=(S-a_*)/8$ and error $e_*/8$. This yields $U\le S-dK+d e_*/8$. Therefore for **any** integral upper bound $k_*$ on the actual multiplier,
$$
 \int D\le\frac{\gamma}{g}
   \left((S-dK)k_*+\frac{5d}8\,162057981102\right).
$$
Accepted `NarrowEnergy.joint` proves this implication and `universal` gives 11.832063256 with $k_*=5$. The multiplier on the nonconstant error still uses five. The zero-root case was already discharged separately.
