# The response on a single proposal

Use the [input conditions](inputs.md) and the [original pooled price](../residualrank/response.md). At a reached prefix use the actual prospective mask set and fresh point. Before every moment calculation cap the binary energy by 224 where it occurs. The independent opening deviation O is charged after this step. All cells from all three response planes use this same mask set.

## Choosing the blocks

Use the [column indices](../fullrankearly/README.md#which-channels-are-covered). In column j put $v_d=171(j-d)\bmod512$ for $d=0,1,2$. Each plane uses indices $v_d,v_d+512$ in each block. The new masks are those of the chosen blocks. All remaining masks are old. Make one of these choices from the input tests and the column alone.

| Rule | New blocks in 16 through 28 | Required E0 rows |
|---|---|---|
| Eleven | Omit 22 and 23 | None |
| Split | Omit 23. Also omit 22 if any $v_d\ge448$ | None |
| Twelve | Omit 23 | 60 |
| All | Omit none | 60 through 64 |

Let n be the resulting number of blocks in this column. The split omits 22 in 192 columns, 64 for each plane. The [forward placement](placements.py) and [separate enumeration](independent.py) check all 512 choices. In the new set the $4n$ low and middle cells use disjoint native word sets. Separately, the $2n$ high cells are in distinct T1 rows. Both projections have uniform comparison by the [T1 fiber](../fullrankearly/README.md#adding-the-remaining-rows). Each costs at most $\tau=201/200$ for its digit grid including early selection. The projections need not be independent of each other. No conditional law of the old inputs given the new ones is assumed.

## Energy on the earlier part

Use [the energy notation](../jointcost/energy.md) for the old set of $60-2n$ cells and the new set of $2n$ cells. Compute upper means of the nonnegative old quantities $U_o,R_o$ on any reached event of mass p. Sum cell estimates by the triangle inequality. The counts in [shape](../earlierenergy/old_cells.py) classify the first 34 terms at $v=v_2$. Increase the T1 count by $26-2n$ to include every removed block. Valuations below are for the actual physical shape of each column.

### L1 response cells

Use the low and carried middle bounds of [the earlier calculation](../earlierenergy/earlier.md) for eight cells of each kind. The signed input used there is unnecessary under condition 2. Here is the change to that proof.

For each fixed L1 column the 44 T0 slots are from 44 independent uniform images, four occurrences of each of the eleven slot numbers u. Extend the low and carried middle residues to stops. Drop the L1 pass on the nonnegative energy or spectral moment before expanding characters. At fixed earlier data average the independent signs and supports of the S1 rows. Bound the factors from the other rows by one. Only then enlarge the tape projection in the nonnegative bound on the absolute character expectation. A slot uses eight consecutive planes of 256 digits and therefore at most 512 native words of its image. Enlarge only the used words to their centered 32-bit grids. Their total density including selection is at most
$$
              (251/250)(2^{32}/q)^{44\cdot512}<\tau .
$$

For each u divide its four occurrences into two pairs. For the middle calculation, write $f_u$ for the exponential upper comparison of one occurrence after the top-plane deletions in [the repeated-image argument](../earlierenergy/earlier.md#the-repeated-t0-image). The two occurrences in a pair have identical marginal law. Cauchy bounds the product expectation of the two pairs by the square root of the product of their second moments. Within each pair at each u, the two factors of that second moment have expectation at most $\mathbb E f_u^4$ together, by Cauchy. Distinct u within each side still use independent grids. Thus the two sides are bounded exactly as in the earlier argument with multiplicities 2 and 2 at every u. Within a slot the same digit can still enter several shifts. Apply the same read-count Hölder inequality there. All eleven splits qualify for the bound $C(k)=\max(F_1F_3,F_2^2)$, so the earlier allowance for just six splits suffices. The mean and spectral tables follow without modification.

For a low character other than pure parity the same pairing gives the multiplicity-two comparison on both sides. The triangular odd minor uses at least 98 retained shifts per slot, giving $(3/5)^{98\cdot44/8}<2^{-390}$. For pure parity the squared support comparison holds on each slot, including its top digit. Keeping even one occurrence per u and using Cauchy gives at most $(2^{-91})^{11/2}$. These estimates precede the density factor. This proves the use of [the original low moments](../earlierenergy/earlier.md#the-eight-low-l1-cells). Dependencies between different physical columns play no role in the sum of upper means.

For the eight L1 high cells use [the general comparison](../highcost/high.md#bounds-on-any-reached-event) with 110 slots in each L1 column. The sharper estimates for a sparse signed L0 input are unnecessary.

### Openings, T1 and the suffix

For E1 from rows below 65 take the deterministic caps $(14336,103000)$. In the even variant, rows below 60 use $(6144,34756)$ by [the support bound](../earlierenergy/earlier.md#e1-and-the-suffix). Indeed the logical support is even, leaving 32 weights one and 32 weights two. There are 32 physical pairs at distance 64, giving $R\le\sqrt{32}U$.

Each row 65 through 109 contains a whole T0 label. It is uniform by condition 2. For each such row use its own label in [the augmented-rank estimate](../earlierenergy/earlier.md#e1-and-the-suffix), followed by [the sharper spectral bound](../earlierenergy/earlier.md#sharper-dense-e1-spectral-option). A Boolean position and lane select each of the 176 rows needed there. The test depends only on that label. All other contributions to the partial can be held fixed before exposing the E1 point. In row 109 the binary suffix is already determined by earlier draws. The failure contribution $e/p$ in the original estimates is paid in each marginal upper mean, so the rows may use different labels. The fresh E1 point is shared.

For every earlier T1 cell through row 108, after observing $T_0$ and the independent coins the multiplier is fixed and the tape in the first 256 positions is uniform by tail repair. A zero row yields zero. Every nonzero row has a short unit, hence gives a uniform product. Use the one-cell grid and spectral estimates of [the general high comparison](../highcost/high.md#bounds-on-any-reached-event). This applies to removed blocks even when their products have relations. Keep the [binary, zero and general caps](../earlierenergy/earlier.md#e1-and-the-suffix) elsewhere.

For the new set use [the two new upper means](../jointcost/energy.md#the-new-set) with $2n$ replacing 26 throughout. In particular the energy variance is $2n\cdot157352$, and the Gaussian comparison uses $2n$ complex coordinates and total noncentrality $2n\cdot3584/4760$. [The independent recurrence](independent.py) checks every moment used at 22, 24 and 26 cells.

## The centered quadratic

In [the two edge sets](../jointcost/masks.md#split-the-centered-high-quadratic-by-edges) keep the old off-diagonal form A and the complementary form B with coefficient $c=3/126976$. Write I for the diagonal part centered under the true support law. Put
$$
 \begin{aligned}
 \kappa&=171/10^6,& a&=\kappa R_o,& b&=\kappa\sqrt{(2U_o+U_n)Z_n},\\
 \eta&=1.774,& h&=296+(1286/10^6)(U_o+U_n).
 \end{aligned}
$$
Here $Z_n$ is the maximum new spectral sum in [the edge comparison](../jointcost/masks.md#split-the-centered-high-quadratic-by-edges). On a pass the high digit pair has energy at most $h+A+B+I$. In fact the intercept uses $448\cdot83776/126976\le296$ and the mean diagonal uses $54.408c\le0.001286$. For the latter, each shift uses twice the block energy less the energy in one of four residue classes. The minimum expected count of a residue is at least 7.592. Use the [centered support estimate](../mixedcost/README.md#high-moments-with-the-support-fluctuation-included) with the new coefficient, giving $\|I\|_{4,m}\le14$ since $11c/(5/258048)<14$.

The [fourth moment proof](../mixedcost/README.md#the-off-diagonal-fourth-moment) applies separately to A and B. In either case deletion depends only on the two block indices. Simultaneous rotation by four preserves the signed edge array with the wrap signs and preserves the row loads. Rotation by 64 still commutes with the array and squares to $-1$. Thus the eigenvalue multiplicity, four-cycle average, support probabilities and row-load bound in that proof apply without change. For squared edge sum L, the fourth moment is at most $9.9 L^2/256$. The [two trace bounds](../jointcost/masks.md#split-the-centered-high-quadratic-by-edges) give $L\le16a^2$ or $16b^2$ respectively. Consequently
$$
 \|A\|_{2,m}\le a,\quad\|A\|_{4,m}\le\eta a,\quad
 \mathbb E_m |A|^3\le\eta^2 a^3,\quad\|B\|_{4,m}\le\eta b.
$$
The third estimate uses Cauchy. The subscript m always means the raw mask law at that prefix. The signs center A for each set of supports. No joint independence of A, B and I is needed.

## Low digits, carry and opening

Use the [exact low and carried middle identity](../jointcost/masks.md#two-sets-of-masks) with the same parity correction J. The per-block squared support bound there works on the $2n$ disjoint low cells. For the worst $n=11$ the [computed collision bound](placements.py) $m_0\le0.002037$ gives
$$
  512\tau\,224^8 m_0^{11}/(19^4-129400)^2<2^{-46}.
$$
Thus $\|J\|_{4,m}\le19$ on the retained prefixes. For $Y$, the rest of the low and carried middle deviation, use [the conditional moments](../jointcost/masks.md#averaging-over-the-new-masks-first) with n blocks per channel and one independent digit group. The proof is uniform over all choices of the old masks. Each moment uses its own projection before any selection. In particular there is no change to the carry formula or the factors for a repeated site.

Use $f_r,d_r,b_p$ as in [the combined norm](../jointcost/masks.md#the-combined-norm-at-a-reached-event). In forming $d_r$ start the decreasing step bound for a at $(60-2n)103000\kappa$ on mass $2^{-60}$. Use the actual number of old cells even on this first interval. With the improved moments above the second and fourth upper bounds for $Y+A$ become
$$
 v=f_2+2 f_1d_1+d_2,\qquad
 f=f_4+4f_3d_1+6f_2d_2+4\eta^2 f_1d_3+\eta^4 d_2^2 .
$$
As there, condition on the old masks first, then use Cauchy on the chosen prefix event. Add $0.004 f^{3/4}+6N v+8N\cdot397 f_1+3N^2$ to f for columns with an opening, using $N=157353$. Denote the corrected value by $f'$, or take $f'=f$ with no opening. The required prefix fourth norm is now
$$
       M_*=\|Y+A+B+I+J+O\|_{4,m}.
$$
The upper mean on an event of mass p is $(f')^{1/4}+\eta b_p+14+19$ by the triangle inequality at each prefix and then Jensen. The deterministic cap 41,000 still holds by applying the same off-diagonal estimate to the full form before splitting. The old center limits $296\le h\le1557$ are valid.

Use the [original tariff](../jointcost/README.md#from-the-actual-raw-proposal-to-a-fourth-norm) and [initial-segment comparisons](../signed/README.md#combining-dependent-prices) with these two upper means. The estimates on arbitrary events, extension by zero, upper means for masses above $1/8$ and rounding rules are those of [the prefix argument](../jointcost/energy.md#subsets-of-reached-prefixes). Increasing the lists is justified on their integrals, without a pointwise quantile assumption on either mean.
