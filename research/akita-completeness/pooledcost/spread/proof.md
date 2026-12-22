# Pricing a reached prefix

The input lemmas are in [families.md](families.md). Use the locked honest experiment of `historymass/README.md` and `pooledcost/law.md` with $q=2^{32}-99$. The tape has one random value for each address. Distinct ideal stream labels provide fresh coins. Fix the admissible request and ordinary query before sampling. Pay the first-success bound of `carry/argument.md` through L1 once on each nonnegative raw test. Its density is at most $251/250$. Use one original, unselected L2 mask set and its independent opening point, shared by all columns. All prefix laws below are unreweighted submeasures of the actual reached law, extended by zero onto a space of total mass one. Earlier losses have their original masses. Dropping a stop or another good-event indicator on a nonnegative upper test does not condition the test on success.

Write $S=512\cdot10^9$, $\alpha=3/5$, $\beta=37/25000$, $\gamma=200/199$ and $g=S-\alpha\cdot509958579976$. Keep $m(x_D)$ exactly as in `pooledcost/Statement.lean`, including its zero branch, and $V=\sum_j W_j$. On an enabled pass the proposal is $P=\min(S-\alpha V,(\sum C_j-\alpha V)_+)$, zero otherwise, by `PooledCost.RawCost.identity` and the definition of pooled. If
$$
  \mathbb E_{\rm proposal}P\le\sum_j W_j(s'_j+\beta z_j),\qquad s'_j\ge0,
$$
then `PooledCost.ImageSpread.price` gives
$$
 D\le\frac{\gamma}{g}m(x_D)\sum_j W_j\left[s'_j+\beta(z_j-1)_+\right]. \tag{1}
$$
The Lean statement uses rational arguments. For real fourth roots, take rational upper approximations to each z and pass to the limit by continuity of the right side. The mask and point expectation precedes this inequality. We now supply the hypothesis by adding standalone positive excesses for columns outside 96–111 and two positive excesses on **whole blocks** 96–103 and 104–111. This is valid by the subadditivity of the positive part and dropping the cap for an upper bound. Replace the binary energy by 224 where present before any point averaging.

## Signed moments

Use the full notation of `fiveactive/moments.md`. Let $X,Y$ be the true low and carried-middle pair energies centered at 9632 each, extended through stops by residues. Use $X_H,Y_H$ on the high pair, $A,B,I$ for the old, other and diagonal centered quadratic terms, and $U$ for the high input energy. Put
$$
  T=X+Y+A+B+I+(5/4096)(16Y_H+X_H),\qquad
  h=6405/32+(2267/2150400)U.
$$
The slope equals $54.408(5/258048)$. On a passing mask the six response cells have energy at most $19264+h+T$ by the carry inequality of `carriedcost/README.md` and the original edge estimates. Let $O$ be the centered opening contribution when used. The norm to price is $\|T+O\|_4$ in columns 0–239 outside 96–111, and $\|T\|_4$ elsewhere. Norms at the prefix are taken over the raw proposal. The cap 51,000 for the norm and $h\le1557$ from `fiveactive/moments.md` remain valid.

For a physical column j use $v_d=171(j-d)\bmod512$, $d=0,1,2$, and channels $v_d,v_d+512$. In block b the T1 row of channel w is $\lfloor(1024b+w-15808)/128\rfloor$ in the T1 interval. For middle and high separately use the five late blocks 24–28 and seven early blocks 16–22 if $v_d<448$, 15–21 otherwise. Each early block reads a pair four rows apart, starting in one of five lists $r_0+8i$, $0\le i<7$, $r_0\in\{0,4,5,6,7\}$. A fixed omitted row removes at most one pair per list. Write n for the 6 or 7 retained pairs. The two planes can have different n.

Keep the original 12-block split for the high quadratic, chosen by the middle plane. For Fourier averaging alone, discard omitted blocks' bounds of modulus at most one. The remaining n early pairs still have the joint comparison with ten late cells separately for each pair. Each early pair is averaged with exponent n instead of seven. Keep the comparison of two late blocks for ordinary low errors and its separate high-plane counterpart. The comparison fixes only the other selected-block observations required in `middlepartial/sources.md`. They are available by the source lemmas. No independence of earlier setup-dependent observations from these products is required.

### Extra factors when all nonconstant sites are on one side

Let m be the number of distinct nonconstant sites in a middle monomial of degree at most four. For a monomial supported on just one channel retain its four earlier low L1 cells. Their indices $1024b+w$ for $b<12$ have $\lfloor(1024b+w)/16\rfloor\bmod3=0$. All other earlier factors have modulus at most one. Use only the **whole-draw signed** estimates for this improvement. In the conditional mixed terms with A one must still use the previous absolute envelopes.

Use the nonnegative shift factors in `middlecost/middle.md`. Write L for the product over the five late blocks, $E_i$ for an early T1 pair factor and $G_b$ for a low L1 block factor. At each allowed order s the arithmetic-geometric mean inequality gives
$$
   L^s\prod_{i=1}^n E_i^s\prod_{b=1}^4G_b^s
       \le \frac{1}{4n}\sum_{i,b} L^s E_i^{ns} G_b^{4s}. \tag{2}
$$
For a fixed term the factors of L and $E_i$ use no L1 masks. Drop the L1 pass on the nonnegative comparison using the residue extension. Average the L1 masks with the setup and L0 coins fixed. For the function $f=G_b^{4s}$ on the 128 low residues use the Fourier comparison from `sparsecost/sources.md`, section Four earlier low cells. In the repeated class the earlier image data x is one common uniform T0 value. In the varying class x is the whole T0 vector.

In both cases every nonconstant low character has conditional bias bounded by $B_\lambda(x)$, the product of the absolute contributions from the 44 image slots. All other L1 factors have modulus at most one. The bound obeys
$$
  \mathbb E_x B_\lambda(x)\le \rho\,2^{-390}
$$
by `repeatcost/response.md` and `carriedcost/repeated.md` for the repeated class, or `fullcost/estimates.md`, section L1 response cells, for the varying class. Here $\rho=(2^{32}/q)^l$, with $l=2048$ or $44\cdot512$. The latter estimate uses four occurrences of each slot from independent labels within the one selected column. The nonparity and parity estimates before density are $(3/5)^{98\cdot44/8}$ and $(2^{-91})^{11/2}$. The conditional error for f depends only on x through these bounds and has x-average at most $\rho\,2^{-134}$ since $0\le f\le1$ and the absolute transform mass is at most $2^{256}$ by Parseval.

Now use the ten-late and one-early-pair projection conditional on x and L0 coins, with the earlier error term held as a function of x. Drop its good indicator only after this step. The full comparison density fits in
$$
 \tau=201/200\ \ge (251/250)(2^{32}/q)^{44\cdot512+12\cdot128}.
$$
For each site in a class of j active locations use `book.phase` with arguments $(m,m,1,s,5,\mathrm{False},j)$, $(m,nm,1,s,n,\mathrm{False},j)$ and $(m,4m,1,s,4,\mathrm{False},j)$. The independent-coordinate read exponents are $2ms$, $2nms$, $8ms$. These are the load calculation in `fiveactive/moments.md` and the single-side calculation in `sparsecost/sources.md` on the same term of (2). If the last site's weights are $u_i$ after dividing by the grid unit, absorb the low error by
$$
    \prod_i u_i^s+2^{-134}
        \le \prod_i (u_i^{ms}+2^{-134})^{1/m}.
$$
This is Hölder on two points. `single_side.include_bias` checks the upward root by an exact integer inequality. The first two factors are unchanged on two-sided monomials except for the replacement of seven by n, and the low factor is then omitted altogether. The deleted odd terms in `fiveactive/moments.md` have nonpositive sign under the original whole mask mean. The same upward grid and downward deleted-grid sums apply with the new weights.

Use the event means on the entire 481-point grid as in `pairedlanes/pricing.md`. For every $m,s$ with $ms\le64$ and s in the old order list, the factor on mass p is $(\tau/p)^{1/s}$. Add $s=1$ only to the signed expectations. Keep order two for the low error. Keep the conditional absolute calculations for $F_1,F_2,F_3$ at orders at least two, with no $G_b$ factors. In `charged_profiles.py` the tag of each memoized moment includes n and whether the signed comparison is allowed. The additional low factors never enter the old-mask Cauchy estimates.

### High resources and the opening outside the two blocks

Leave the 36 old high inputs unchanged. In the new set, count intact high pairs in the **middle-selected** early blocks, excluding rows outside 0–59 and the pairs touching the chosen omission. If this count is c, put one intact pair with the ten late cells. Use $c-1$ other groups of size two and $14-2c-e$ singletons, where $e=1_{v_1\ge448}$. Here $c\ge5$. The dense E1 term when $e=1$ is paid by its old marginal U and eight times its R bound. This is the triangle comparison of `fiveactive/moments.md` with possibly one extra split of a pair. Each remaining singleton can be zero or have the uniform comparison. For nonnegative energy and spectral maxima a structural zero singleton costs zero. The same rules apply to the row-60 boundary. The high residue moment itself uses its high-selected list, separate from these groupings.

Use the old moment sums $d_i,\bar b$, the old capped U means and the initial upper bound at $2^{-60}$ of `fiveactive/costs.py`. Only the high resource inputs freeze at $p=1/8$. For signed second and fourth estimates $S_2,S_4$, with $\mu=F_1$ and $\eta=1.774$, use
$$
 v=S_2+2\mu d_1+d_2,\qquad
 f=S_4+4F_3d_1+6F_2d_2+4\eta^2\mu d_3+\eta^4d_2^2 .
$$
On ordinary openings apply the independent-point upper bound of `pairedlanes/pricing.md` with $N=157353$,
$$
 f'=f+.004 f^{3/4}+6Nv+4\cdot4300000\mu+3N^2.
$$
Use $f'=f$ otherwise. Each retained prefix set of mass p then has norm mean bounded by
$$
 (f')^{1/4}+\eta\bar b+11+
     (5/4096)(16 M_4^{1/4}+L_4^{1/4}),
$$
where $M_4,L_4$ are the middle-only signed and low-only high-plane upper means. This is the old conditioning, Cauchy and Minkowski step with the improved signed terms. The deterministic capacities hold on the whole domain of the subsequent rearrangement.

## Prices outside the two blocks

Let $s_j$ be the image energy sum and $m_i=4$ for band 1 or 5 otherwise. Put $e=\lfloor s_j/m_i\rfloor$. The true $W_j$ is the minimum of the sum of individual prices and $m_i p_i(e)$. The lower convex hull $\phi_i$ of the integer prices satisfies $p_i(x)-1\le\phi_i(x)\le p_i(x)$ at all integer x and is increasing. `verify_prices.py` checks this separately. Thus $W_j\ge m_i\phi_i(e)\ge m_i(p_i(e)-1)$.

Outside $j<32$ remove cases with any image cell energy below 2050 or above 7600. They have small mass by the whole-cell law in [families.md](families.md). Do not apply this restriction to the potentially split columns. For each retained integer e use
$$
 w=m_i(p_i(e)-1),\quad
 s=19264+4816\,1_{i<2}+224\,1_{i\in\{1,2\}}+m_i(e+1)-1 .
$$
At tariff index l, the smallest energy reaching that level is $50l-49$. If $C_l>3w/5$, let $k=50l-49-s$. Retain $k\le76272$, the maximal actual passing deviation from the response and opening centers, and use the lower budget
$$
 B_i(h)=\min_{e,l}\,(k-h)
       \left(\frac{\beta w}{C_l-3w/5}\right)^{1/4}.
$$
All retained k exceed 1557. Indeed the scan in `bound.py` checks each positive jump. The capped top tariff also has an ordinary first jump. On a positive charge, $T+O\ge k-h$ with $O=0$ when absent. Thus in (1) one may use $s'_j=0$ and $z_j=(\|T+O\|_4/B_i(h))^4$ by extending the nonnegative fourth power across all stops. For $j<32$ use the original all-energy budget of `jointcost/pair.py` at $\max(h,296)$. Each exact budget is decreasing and concave as a minimum of affine functions. Apply the rearrangement to that exact function first. Only then interpolate lower endpoint enclosures. This avoids assuming concavity of a rounded list. The reverse scan in `verify_prices.py` checks every eligible ordinary jump at all 21 endpoint heights by powering the inequalities directly.

## Two opening blocks

Take a block of eight consecutive columns starting at 96 or 104. Let $V_b=\sum_{j\in b}W_j$, $k_b=\lfloor V_b/\max W_j\rfloor$ and $e_b=\max\lfloor s_j/4\rfloor$. At fixed mask values use `fourword/residual/README.md`, sections A symmetric comparison for unequal weights and Exact prices and discretization. Its positive hinge is taken on the block as a whole. The four-word projection, convex price guide and diagonal inequality give a weighted sum of univariate fees $q_{b,k_b}(N_j)$ for the six actual response-cell energy $N_j$. This uses the supplied levels including cap and the same price guide. It permits only the auxiliary opening energies to be drawn independently. It includes the density $(2^{32}/q)^4$ and TV term $9/(2q^2)$. The physical point error is paid separately. The proof inputs there include `FourWord.Physical.actual` and `Hinge.weighted_comparison` for the local split and hinge with weights $W_j/V_b\le1/k_b$.

Round $e_b$ up to a cap in $6000,6250,6500,6750,7000,7500,14336$. The auxiliary interval grouping also restarts at 5500, 5750 and 8500. `weak.py` uses the locked `certificate.ratios` and `certificate.table`. At each cap C and k it rounds up
$$
 \delta(C,k)=\left\lceil\max_{0\le v\le1721}
   \left[10^6 q_{C,k}(v)-1480
   \left(\frac{(50v-49-19264-620)_+}{1500}\right)^4\right]\right\rceil.
$$
Here v is the bin $\lceil N_j/50\rceil$, and $q_{C,k}(v)$ denotes its table fee. All additions are nonnegative. The independent dynamic program in `verify_prices.py` uses a sparse discrete convolution instead of packed integer powers and agrees in all 80 entries.

Discard mask failures after the nonnegative comparison. On a valid mask $N_j\le19264+h+T$. Applying Minkowski to the positive part and extending through stops gives the hypothesis of (1) with
$$
    s'_j=10^{-6}\delta(C,k_b),\qquad
    z_j=\left(\frac{\|T\|_4+(h-620)_+}{1500}\right)^4. \tag{3}
$$
These constants change only the accounting. The sampler still takes the same proposal.

## An eight-column spread estimate

For each of these two blocks the four layers of eight image cells have positions $(j-240)\bmod512+512r$ in the 2,400 image digits, $0\le r<4$. Each layer occupies all eight digits of one image word-vector in blocks 4, 11, 17 and 23, respectively. On its uniform projection enlarged to the full digit grid the eight energies are independent copies of E with generating polynomial
$$
  16^{-128}\bigg(\sum_{d=-8}^7 z^{d^2}\bigg)^{32}
  \bigg(\sum_{d=-8}^7 z^{2d^2}\bigg)^{96}.
$$
Let $S_7$ be the independent sum of the other seven energies on that layer. No joint law across layers is assumed.

Fix j. Let X be its four-layer average and Y the average of the other 28 cells. Write $u=\lfloor Y\rfloor$. By convexity of $\phi_1$ and the loss of less than one unit on averaging floored values,
$$
 W_j\le4p_1(\lfloor X\rfloor),\qquad
 \sum_{l\ne j} W_l\ge28\phi_1(u-1)\ge28(p_1(u-1)-1)
$$
for $Y\ge3901$. The integer scan in `spread.py` proves for $3901\le u\le14336$ that
$$
 (k-1)p_1(\min(14336,u+d_k))\le7(p_1(u-1)-1)
$$
with $d_k=2933,1794,1182,768,456,207,-2$ for k from 2 to 8. Hence $k_b<k$ requires some j with $Y<3901$ or $X-Y>d_k$.

For $s>0$ this gives
$$
 \Pr[G,\ k_b<k]\le
 8\tau\left[
 \frac{\mathbb E(7\cdot3901+170-S_7)_+}{170}+
 \frac{\mathbb E(7E-S_7-7(d_k-s))_+}{7s}\right]. \tag{4}
$$
Indeed for the first inequality take the hinge of the four-layer mean and bound it by the average of layer hinges. For the second use the difference on each same layer. Sum over the eight choices. This is `PooledCost.ImageSpread.tail` with $a=170/7$, $b=s$, $u=3901$ and $d=d_k$. At positions off the retained submeasure take $x=0,y=20000$ so both tests vanish. Finite submeasures can include a dummy atom or be split into retained and dropped parts. The layer hypothesis follows by testing a single projection at a time. Similarly for $t>0$,
$$
 \Pr[G,\ e_b>C]\le8\tau\,\mathbb E(E-C+t)_+/t .
$$
Use the smallest of the tested bounds and one. In particular the ceilings in ppb for $k_b<2,3,4,5$ are 5, 421046, 65559160 and 745489689. The cap 6000 tail costs at most 38020288 ppb. These are upper bounds on reached mass on the retained submeasure.

The recurrence in `spread.py` computes the unnormalized coefficients of E and $S_7$ by logarithmic differentiation. For $A=\sum z^{d^2}$, $B=\sum z^{2d^2}$ and $F=A^{32n}B^{96n}$ use $ABF'=n(32A'B+96AB')F$. It checks every division, the exact total mass and first moment, and agreement with the old one-cell distribution. Prefix sums of counts and of energy times counts evaluate each hinge at integer arguments exactly.

## Integrating the charge

For $s'_j=0$ use the sorted lists of `pairedlanes/pricing.md` with the updated signed profiles. For (3) treat the term containing $z_j$ the same way. The functions of the norm and h are increasing, separately convex and supermodular. For ordinary terms this follows from the product of the fourth power of the norm with the inverse fourth power of a positive decreasing concave function, followed by the positive part at one. For the two blocks it follows from the convex increasing function of the sum of the norm and $(h-620)_+$. The other two factors are the nonnegative weight and multiplier upper bound. Apply the initial-integral comparison of `signed/README.md`, section Combining dependent prices. This uses bounds on upper event means, never a pointwise quantile inference for the norm or height. The original sorted lists for $m(x_D)$ use the moments in `signed/credit.md` and `splitprice/split.py` with density enlarged throughout to $201/200$. Keep four split singletons for all input classes. For $j<32$ use four whole-cell weights and a doubled-half weight with the extra rounding unit. The other columns use $m_i$ whole weights.

To integrate $\delta$, adjoin the zero row $\delta(0,k)=0$ and the zero column $\delta(C,9)=0$. For successive caps $a,b$ starting with zero, and $k=1,\ldots,8$, use the increment
$$
 \delta(b,k)-\delta(b,k+1)-\delta(a,k)+\delta(a,k+1).
$$
The sum with indicators $1_{e_b>a}1_{k_b\le k}$ telescopes to the desired fee. The first cap indicator is always true here. Keep positive increments only. The mass of each event is at most the smaller of the two previous tail bounds. Integrate the decreasing product of the weight and multiplier lists on this initial mass. Multiply by 16 for the two blocks, by $\gamma/g$, and by $10^9/10^6$. This upper comparison makes no assumption on dependence of the fee, the actual price, the guard or the masks.

Use $432\cdot10^{-12}+2^{-39}$ and the positive direct guard tail $(\|x_{V,+}\|_{24}/.8)^{24}$ from `pairedlanes/pricing.md` with the revised density. The two guard norm ceilings in millionths are 213568 and 227663. The inherited allowance includes $5\cdot10^{-12}$ for images. Add $204\cdot10^{-12}$ for the common four-word opening exception, $2^{-48}$ for extra source tests and activation as in [families.md](families.md), and
$$
  2400\tau\Pr_{\rm grid}(E<2050\text{ or }E>7600).
$$
The last probability including the factor is at most $29410883/10^{15}$. Apply $5\gamma S/g$ to all lost mass. No subtraction using the probability of early stops is taken.

The arithmetic without any omitted pair gives 54,086 ppb before the weak surcharge, 7,599 ppb for the surcharge and 376 ppb for exceptions, each displayed rounded up. One final ceiling of the unrounded sum gives **62,060 ppb**. With a fixed omitted row the largest of the 60 recomputed ceilings is **86,105 ppb**. Both use (1) on the retained reached measure.
