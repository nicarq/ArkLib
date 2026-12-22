# Low cells and the eight carried middle resources

Use [A and the raw setup convention](projections.md). Choose a fixed row basis of M in the higher-rank field, omitting at most 23 labels. Fix all components of the opposite field. On each basis image, the one or two consecutive word groups of any one T0 slot give independent uniform native words. Different basis labels give independent samples. The rest of the setup can be dependent. For every character comparison below, first take the L1 mask average at fixed setup, and discard unwanted **mask factors** in absolute value. Only the remaining nonnegative product uses the grid comparison. With this order, neither the nonlinear suffix nor a prior setup observation has to be independent of the selected grids.

Extend low and carried middle residues to failures before dropping the L1 pass. Keep the same earlier-coin convention and pay at most $251/250$ for selection on the nonnegative raw tests. Separate this selection multiplier from the raw bias calculations.

## One low cell

In one L1 column there are 44 distinct labels in 44 different rows. At least 21 are in the basis. Let L denote one low cell of 128 digits and $L_*$ an independent uniform grid on these logical digits. For any fixed complex f on the grid we have
$$
 \left|\mathbb E_{\rm L1}[f(L)\mid U]-\mathbb E f(L_*)\right|\le e_f(T_0),
 \qquad \mathbb E_{T_0} e_f(T_0)\le 2^{-300}\sqrt{\operatorname{Var} f(L_*)}. \tag{1}
$$
Here and throughout this note, the L1 mean is one raw mask mean. Other earlier coins can be fixed. The envelope in (1) is the sum of absolute normalized Fourier coefficients away from zero multiplied by the corresponding products of absolute retained mask means. It depends only on the T0 grids for the given fixed f. Use Parseval and Cauchy after averaging those products, as in [the dependent comparison](../dependent/README.md).

Write $\rho=(2^{32}/q)^{512}$. There are $\binom{16}j(2^{32}-1)^j$ labels with j active lanes of eight taps modulo 16. For each retained mask use the smaller of [the one-slot bound](../../lowcost/activity.md#a-bound-using-just-one-slot) and the square root of [the second-moment bound](../slots.md#each-active-lane). The former, `bias(1)`, includes the grid density. For pure parity the smaller collision bound $\sqrt{\rho\,\operatorname{collision}(121)}$ already fits both. The retained labels are independent given the opposite field, with bounds uniform in that field. The sum of the squares of the resulting 21-factor products is below $2^{-600}$ by [observations.py](observations.py).

For the high resources U and R, the reference moments of order s are at least $4816^s$ by Jensen and $R\ge U$ from Cauchy on the frequency average. The caps are 14,336 and 103,000 respectively. Thus (1) fits the reference moment multiplier $201/200$ including selection through orders 100 and 48 respectively. Use the [existing low energy and spectral comparison](../../earlierenergy/earlier.md#the-eight-low-l1-cells) with those orders. A zero low cell has raw probability at most $16^{-128}+2^{-300}$.

## Four simultaneous low cells

Fix one physical L2 channel w. Blocks $b<12$ with $\lfloor(1024b+w)/16\rfloor\bmod3=0$ read four low L1 cells. Their L1 columns are 64 apart. In each of the 43 S rows 66 through 108, pick the four T0 labels in these columns. All 172 labels are distinct. Keep 20 rows with all four in the basis. A **single** L1 mask acts on the four slots within a retained row. The four grids are independent and the masks are independent between rows.

Equation (1) holds for the joint 512 digits, with $2^{-153}$ in place of $2^{-300}$. We prove the square sum for this stronger projection. Use 64 lanes of eight taps. Call a lane large when at least one tap is indivisible by eight. Let t be the number of large lanes. Each has $2^{32}-2^8$ possible labels. Every other lane has $2^8$ choices.

* For $t\le8$ with a nonzero parity-only lane, expand the squared mask mean with masks $m,m'$. That lane forces the binary support collision of [the lane bound](../slots.md#each-active-lane) on the full grid. Indeed its labels are 0 or 8, its words are disjoint from the other lanes and every selected digit has uniform parity even for the top plane conditional on lower digits. The cost per row for the square is at most $\rho^4\operatorname{collision}(121)$.
* For $1\le t\le8$ with no parity-only contribution, take a lane containing a tap of least 2-adic order over all four cells. The [single-slot proof](../../lowcost/activity.md#a-bound-using-just-one-slot) applies after fixing all other lanes. Their offsets are on the very same normalized phase grid. Only the chosen lane needs its slot’s word-grid enlargement for this direct mean bound. The three other basis images are independent of it, so their words can be fixed on the original law. Thus `bias(1)` alone suffices. The checker allows $\rho^4$ on the square for this case.
* For $t\ge9$ expand the squared mask mean again. In each large lane divide by the greatest common power of two of its taps and reduce the normalized filter modulo four. It has at least one odd tap. A nonzero output on the signed difference $m-m'$ forces a nonzero original digit label modulo 16, since at most two powers of two were removed. Use [the word estimate](../slots.md#a-single-field-word) with lower cost $u=19/25$ and upper cost $v=91/100$. At most sixteen positions per lane have the upper cost. These estimates multiply even over different digit planes of the same word.

For the last case apply Hölder on the common pair of masks to the t lanes, using power t for each. For fixed $m'$ any prescribed output modulo four in one lane has at most $3^7$ preimages m. In fact the 128 cyclic equations use a filter in an interval of length eight with wrap signs. Translate the first odd tap to the diagonal and cut there. Modulo two, 121 successive equations have a triangular unit minor in 121 inputs, since the forward odd offsets span at most seven. Its determinant is odd, so this minor works modulo four as well. The other seven mask entries each have only three possible values and modulo four determines each of the remaining entries on $\{-1,0,1\}$. Each admissible signed mask has probability $2^{-129}$. Summing over all outputs with one zero and three nonzero symbols per position gives the per-row square bound
$$
 \rho^4\,\frac{3^7}{2^{129}}
        (1+3u^t)^{112}(1+3v^t)^{16}.
$$
The t Hölder roots cancel. [four_cells.py](four_cells.py) checks the three counts cover every nonconstant label once and their squared products over 20 rows sum to less than $2^{-306}$. It also enumerates the native labels for all 1,024 channels. These are raw marginal bounds, uniform in the fixed opposite field.

For the [one-sided carried comparison](../../sparsecost/sources.md) use f equal to the product of **all four** selected low block factors raised to the event moment order s. On the reference grid the factors use disjoint digits. One can therefore use `book.phase(m,m,1,s,4,False,j)` at m distinct nonconstant sites with j in the given residue class. The comparison error is at most $2^{-153}$ before selection since $0\le f\le1$. Apply [the earlier two-point bound](../spread/proof.md#extra-factors-when-all-nonconstant-sites-are-on-one-side) with its looser error $2^{-134}$. The conditional T1 projection is used at fixed $T_0$ before averaging the envelope. This argument requires the whole L2 mask mean and a monomial supported on the indicated channel.

## Eight carried middle cells

For the high plane let $p=v_2$. The eight middle addresses among $p+512k<12288$ have L1 columns 32 apart. All 352 label occurrences are distinct, with four occurrences of each of the eleven slot numbers in each column. These counts are [checked at every placement](observations.log). Write $j_i$ for the number of omitted labels at the ith cell. Then $\sum_i j_i\le23$. No independence between the eight resource values will be used.

For one such cell apply [the carried character calculation](../../earlierenergy/earlier.md#the-repeated-t0-image) to the retained masks only. If j labels are omitted the available shift weight in units of .245 is at least
$$
       w(j)=101(44-j)+23\max(0,12-j).
$$
Indeed all retained slots keep 101 after removing shifts touching the top, and twelve slots before omissions have no top. The retained lower-digit grids are independent. On n active sites with maximum lane occupancy r each logical digit is read at most r times. Apply the independent-coordinate Hölder inequality with this exponent. In the notation of the cited calculation use the kernel
$$
 f(x)=\exp\{(.245r/4)(\cos(2\pi x/128)-1)\},
 \qquad b_{n,r}(k)=\left(\sum_a\widehat f(a)d(ak)^n\right)^{w(j)/(rn)}.
$$
This is the single-copy estimate with no split into orientations. The raw density is at most $(2^{32}/q)^{44\cdot512}$ and the combined multiplier fits $201/200$.

[carry_grid.py](carry_grid.py) supplies these coefficients to [the existing moment sum](../../earlierenergy/middle_grid.py) at $j=0,6,12,18,23$. For fixed positive test t the exact comparison sum, before rounding, is a sum of nonnegative terms with logarithms affine in j between adjacent knots. This follows by expanding the powers of the weighted Fourier sums, since $w(j)$ is affine there. Its logarithm is convex by Hölder. Interpolate **upper bounds on the logarithm** at the same t. Apply the energy and directional Jensen bounds at event mass p, then minimize over t separately for each j. Use the same direction factor .9807, Cauchy for R and the deterministic caps. The [aggregation](aggregate.py) maximizes each sum of eight ceilings by the recurrence
$$
 D_1(k)=c_k,\qquad D_{i+1}(k)=\max_{0\le a\le k}(D_i(k-a)+c_a).
$$
The ceilings are checked nondecreasing, so $D_8(23)$ suffices. In a price table use one eighth of each resulting sum as the per-cell entry, always with multiplicity eight. See [the endpoint sample](aggregate.log).

For the standalone tables use a fresh temporary folder, export its absolute path as `TMPDIR` and redirect `python3 -B carry_grid.py` to `$TMPDIR/carry_grid.log` before running `python3 -B aggregate.py`. The [driver](../../leanpool/experiment.py) does this in the full replay.
