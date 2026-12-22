# Fourth moment for a high pair

## Law and ordering

Use the request, query, setup and independent fresh labels of [the experiment](../../historymass/README.md#experiment) and [the response law](../law.md). Paths below start from the research directory. Use `reference/model.py` for the L0 response radix correction. Start with one prospective draw at each of L0, L1 and L2. Extend unused randomness for an upper bound, with zero contribution at earlier stops. Put \(H=0\) on any invalid decomposition under consideration. The arguments also cover dropping additional stop tests on nonnegative contributions. No step divides by the probability of reaching a particular prefix.

Choose an auxiliary \(j\) uniformly on the 512 columns, independently. Its two high channels read the cells at
\[
 r+512k,\qquad r=171(j-2)\bmod 512,\qquad 0\le k<60.
\]
Block \(b\) comprises \(k=2b,2b+1\) on sides 0 and 1. Use `fourword/residual/envelope.md` and the packing in `law/prefix.hpp`. For a logical digit vector \(y\) of length 128 set \(x=P y\) by the stated packing. At each block use one colex support and one vector of independent signs, shared between both sides. The 30 mask draws are independent. Write \(z_{i,t}\) for the resulting integer negacyclic convolution sum on side \(i\) at position \(t\). Write \(w_t=2-1_{4\mid t}\), with \(\sum w_t=224\), \(\sum w_t^2=416\) per side. On a valid decomposition
\[
 H=\sum_{i,t}w_t h(z_{i,t})^2,\qquad h(z)=\lfloor(z+136)/256\rfloor,\qquad -2184\le z\le1911 .
\]

Fix a passing prospective L0 draw and the pre-setup coins needed for the fixed S1 slots. The first 16,768 slots of S1 and the set of active T0 source rows are then fixed. For S1 rows 0 through 108 call a row live if it has a nonzero fixed slot or meets T0 slots from an active row. This is the rule of `shifts/argument.md`. On a side let \(K_i\) count T1 cells in the pair from live rows through 108. This count precedes all setup exposures. A cell from a row known to be inactive vanishes. Classify each side by \(K_i\le4\) or \(K_i\ge5\). All four combinations are charged. We maximize over them separately for each layout after integrating the corresponding conditional comparison. Finally we average over \(j\). This also bounds the integral over the L0 draws and restores zero contributions on their failures.

## Scalar high bound

For the two classes use the following parameters in order. Here \(a_2,a_4,a_5\) are harmonic amplitudes.

| Class | \(10^7c\) | \(b\) | \(a_2\) | \(a_4\) | \(a_5\) |
|---|---:|---:|---:|---:|---:|
| At most four | 237 | .658720 | 0 | 0 | 0 |
| At least five | 194 | .750158 | .46286 | .02058 | .04894 |

For every valid integer the exact finite test in `phases.py` and `audit.py` gives
\[
 h(z)^2\le c z^2+b+\sum_{\ell=2,4,5} a_\ell \cos(\pi\ell(z-125)/128).
\]
At all invalid integers the right side is nonnegative, since \(|z|\ge1912\) there. Set
\[
 Q=\sum_{i,t}c_i w_t z_{i,t}^2,\qquad
 A_{i,\ell}=224^{-1}\sum_t w_t\cos(\pi\ell(z_{i,t}-125)/128).
\]
With threshold \(d\), put \(s=d-224(b_0+b_1)\). On the event of a prefix just before L2, the triangle inequality implies
\[
 \|(H-d)_+\|_4\le \|(Q-s)_+\|_4+
 224\sum_{i,\ell} a_{i,\ell}\|A_{i,\ell}\|_4. \tag{1}
\]
Each term on the right includes the pre-L2 reach indicator. No restriction on the L2 signs or supports is made in bounding it. The opening point and any L2 stop may be forgotten here because \(H=0\) on failures and the upper bounds are nonnegative.

## Price of the harmonics

The first \(2^{98}\) colex supports are disjoint layers, each with \(k\) free sites out of \(n\) and some forced sites. At each step take the greatest \(n\) with \(\binom nk\) at most the remaining count, subtract that count, force \(n\) and decrease \(k\). For factors in \([0,1]\) drop the forced factors. The elementary symmetric mean inequality gives
\[
 \mathbb E_B\prod_{a\in B} f_a
 \le \exp\left(-.245\sum_{a<121}(1-f_a)\right). \tag{2}
\]
Indeed set \(t=\sum_{a<121}(1-f_a)\). In a layer the average is at most \(\exp[-(k/n)(t-(121-n)_+)_+]\). Multiply by \(e^{.245t}\) and sum with the true layer weights. The sum is convex between consecutive breakpoints and is at most one at all endpoints by `certify.py`. This rechecks the required case of `powers/argument.md`.

Fix a side with \(K_i\ge5\). Expand its fourth power using four weighted positions and four auxiliary uniform signs from the cosine formula. For the multiplicity partition \(m=(m_1,\ldots,m_a)\) of four, the total position weight is bounded above by
\[
 \frac{24}{\prod_r (\#\{j:m_j=r\})!}
 \prod_j\frac{32+96\cdot 2^{m_j}}{224^{m_j}m_j!}.
\]
This drops distinctness in the count only. For the sign choices \(u_j\) of one sign among each \(m_j\), use weight \(\prod_j\binom{m_j}{u_j}/16\). The nonzero magnitudes of \(m_j-2u_j\) form a list \(v\) of length \(n\). If it is empty charge one. Otherwise take the modulus of the character average.

Given the earlier witness and L2 supports, averaging the actual mask signs gives a product of cosines. Drop all but five distinct blocks with a live T1 cell on this side and take absolute values. For each such block, at a shift \(a\) the phase is \(\pi\ell L_a/128\) where \(L_a\) is a linear form in the packed cell. Its \(n\) positions are distinct with absolute multipliers \(v\). Signs can include arbitrary negacyclic wraps. Apply (2) independently to the masks. For the five resulting nonnegative factors their product is at most the average of their fifth powers. Each term now uses just one T1 marginal. Remove other tests only on this nonnegative bound. By the live-half comparison of `shifts/argument.md` each such expectation costs at most
\[
 \rho=(2^{32}/q)^{1024},\qquad \epsilon=218\cdot2^{-289},\qquad q=2^{32}-99
\]
in the sense of \(\rho\) times the uniform digit-grid expectation plus \(\epsilon\) times the cap. This includes the possible failure of a nominally live slot. It uses no joint uniformity of cells.

On the independent grid each logical digit feeds at most two physical positions. Therefore it enters at most \(2n\) of the forms across shifts. Integrating one independent digit at a time and applying Hölder of exponent \(2n\) to the factors using that digit, padding by ones, bounds the product integral by the product of the individual \(2n\)-norms. Nested integrations preserve that same exponent. At shift \(a\) the test inside such a norm is
\[
 \exp\{- .245\cdot5\cdot2n(1-|\cos(\pi\ell L_a/128)|)\}.
\]

If \(j\) of the tapped positions are physical singletons, each contributes its own coefficient. An isolated member of a physical pair contributes twice its coefficient on two logical digits. Two members of a pair of magnitudes \(b,c\) contribute magnitudes \(b+c,|b-c|\). Drop zeros. For each resulting list \(l\) of nonnegative logical multipliers, convolve the exact counts of \(\{0,l_k,\ldots,15l_k\}\) and maximize over subtracted offsets from \(7\sum l_k\) to \(8\sum l_k\). These offsets cover all signs. Let \(g_j\) be the maximum test expectation across these choices.

Across 121 shifts the sum of singleton counts is at most \(32n\), since each translated position encounters exactly 32 singletons over 128 shifts. The product bound is maximized by maximizing \(\sum_j p_j\log g_j\) over distributions of mean at most \(32n/121\), then taking the exponential with multiplier \(121/(2n)\). At a vertex there is just one count below or at the allowed mean, or a pair of counts bracketing it with mean equal to it. `phases.py` uses powers and outward rational roots at all vertices. Include \(\rho,\epsilon\), sum the partitions and sign choices, and take the fourth root. The respective norm bounds for frequencies \(2,4,5\) are .090328, .084834 and .084833. This contributes at most 10.687 per charged side in (1).


## A quadratic comparison with the exact supports

For a fixed earlier witness, let \(u_{ba}\in\mathbb R^{256}\) be the two channel inputs from block \(b\), rotated negacyclically by site \(a\) and scaled in each output coordinate by \(\sqrt{c_i w_t}\). Thus \(Q\) is the squared norm of the signed sum on the selected sites. Let
\[
 C_B=\sum_{b,a\in B_b}u_{ba}u_{ba}^{\mathsf T},\quad
 C=\sum_{b,a}u_{ba}u_{ba}^{\mathsf T},\quad
 M=\mathbb E_B C_B.
\]
The first sum ranges over all blocks with their respective selected sites.

For fixed supports, replace each sign by a fresh standard Gaussian to upper bound the expectation of \((Q-s)_+^4\). For one sign coordinate \(t\), holding all others fixed, the test is the positive fourth power of a convex quadratic in \(t\). It is \(C^3\) with nonnegative fourth derivative almost everywhere, with locally absolutely continuous third derivative. Its Hermite cubic matching value and derivative at \(-1,1\) lies below it everywhere, by the fourth derivative remainder with factor \((t-1)^2(t+1)^2\). Convolution with a smooth nonnegative approximate identity and passage to the limit justify this remainder at the joins. The first three moments of a standard Gaussian and a fair sign agree. Repeating gives the comparison. The Gaussian squared norm has the same law as \(g^{\mathsf T} C_B g\) for one independent standard Gaussian output vector \(g\).

Set
\[
 G=g^{\mathsf T}Mg-s,\quad Y=g^{\mathsf T}(C_B-M)g,\quad
 T=\sum_{b,a}(g\cdot u_{ba})^4.
\]
At fixed earlier witness and \(g\) we have
\[
 \mathbb E_B Y=0,\quad \mathbb E_B Y^2\le\alpha T,\quad
 \mathbb E_B Y^4\le\beta T^2. \tag{3}
\]
Here \(\alpha<.217,\ \beta<.206\) are local constants unrelated to tariff parameters. The computation uses their rational values below.

To see (3), in one block put \(x_a=(g\cdot u_{ba})^2\). Site 127 is never used. Subtract the ordinary mean of \(x_0,\ldots,x_{126}\) to obtain \(d_a\), and let \(D=\sum d_a^2\le\sum x_a^2\). Denote \(\sum_{a\in B}d_a\) by \(V\) and its actual mean by \(\eta\). For \(p_a=\Pr(a\in B)\), colex layer enumeration in `charge.py` gives
\[
 \max p_a\le p=.246,\qquad \sum_{a<127}(p_a-31/127)^2\le\delta^2,\quad\delta=.136 .
\]
Hence \(|\eta|\le\delta\sqrt D\). The actual law has density at most \(\nu=\binom{127}{31}/2^{98}\) relative to the uniform 31-subset of 127. Under that uniform law write \(a,b,c,d\) for \(\binom{31}{i}/\binom{127}{i}\) at \(i=1,2,3,4\). Expanding by multiplicities and using \(\sum d_a=0\) gives
\[
 \mathbb E V=0,\quad
 \mathbb E V^2=vD,\quad
 \mathbb E V^3=m\sum d_a^3,\quad
 \mathbb E V^4=u\sum d_a^4+wD^2
\]
with \(v=a-b,\ m=a-3b+2c\ge0,\ u=a-7b+12c-6d\le0,\ w=3(b-2c+d)\). Use variance minimization for the actual second moment and compare the nonnegative \((V-\eta)^4\) for the fourth. Since \(\sum|d_a|^3\le D^{3/2}\), the bounds combine across the independent blocks with
\[
 \alpha=\nu v,\qquad
 \beta=\max(3\alpha^2,\nu(w+4\delta m+6\delta^2 v+\delta^4)).
\]
Indeed the mixed terms have coefficient \(6\alpha^2\) per unordered block pair.

For \(X=G_+\), \((G+Y)_+^4\le(X+Y)^4\). Expand, use (3) and \(|\mathbb E_B Y^3|\le\sqrt{\alpha\beta}\ T^{3/2}\). Apply Hölder over the earlier draws and \(g\). For any \(a_*\ge\|X\|_4,\ \tau\ge(\mathbb E T^2)^{1/4}\) this gives
\[
 \mathbb E(Q-s)_+^4
 \le a_*^4+6\alpha a_*^2\tau^2+4\sqrt{\alpha\beta}\ a_*\tau^3+\beta\tau^4. \tag{4}
\]
The indicators of reaching the pre-L2 prefix remain in this inequality.

For a physical cell put \(U(x)=\|x\|^2\). Suppose \(u_{bi}\ge\|U(x_{bi})\|_4\) for each side and block. Since \(\mathbb E_g (g\cdot u)^8=105\|u\|^8\), Minkowski first over the rotations within a block at fixed inputs and then over blocks and earlier draws gives
\[
 \tau^2=\sqrt{105}\cdot416\sum_b(c_0u_{b0}+c_1u_{b1})^2 \tag{5}
\]
as a sufficient value. Indeed the vector over rotations of \(\|u_{ba}\|^2\) is a sum of translates of the weight vector with nonnegative multipliers of sum \(c_0U(x_{b0})+c_1U(x_{b1})\). Its squared norm is at most 416 times this sum squared. To reduce for inactive T1 cells, start with every cell counted. For every side with at most four live cells delete the square of the corresponding single-side term for each T1 cell in excess of four. Omitted cross terms are nonnegative.

## The mean covariance and its spectral bound

For the mean, the same colex enumeration gives \(62-\sum_{a\equiv t\bmod4}p_a\le54.408\) in each residue class. Thus
\[
 \operatorname{tr} M\le \mu=54.408(c_0 U_0+c_1 U_1),\qquad
 U_i=\sum_b U(x_{bi}).
\]
This uses the actual placement of the weight-one output sites. No random translation of a support is used.

In positive semidefinite order \(M\le p C\). Match their ordered eigenvalues by the min-max principle. The centered quadratic form is a sum of independent variables \(\lambda_j(g_j^2-1)\) in distribution. For a convex test, increasing a nonnegative coefficient increases the expectation, by Jensen conditional on all other terms. Thus the centered part can use the eigenvalues of \(p C\) while keeping the sharper mean \(\mu\). This spectral comparison bounds \(a_*\) only after the support fluctuation in (4) has been handled.

The full-rotation covariance \(C\) commutes with simultaneous negacyclic shift by 64 on the two output sides, since the weights repeat every four sites and all 128 rotations occur. This shift squares to minus the identity, so every real eigenspace has even dimension. Pair equal eigenvalues to express the upper centered law as \(\sum_l a_l(E_l-1)\) with independent unit-mean exponentials and \(a_l\ge0\), with \(\sum a_l^2=2p^2\operatorname{tr}(C^2)\).

For \(f(t)=(t-s)_+^4\) and \(Z=\mu+\sum_l a_l(E_l-1)\), exponential integration by parts gives, at \(a_l>0\),
\[
 \frac{\partial}{\partial a_l^2}\mathbb E f(Z)
 =\tfrac12\mathbb E[E_l f''(Z)]
 =\tfrac12\mathbb E f''(Z+a_lE').
\]
Here \(E'\) is an independent copy, since the size-biased exponential is a sum of two such copies. The polynomial growth permits differentiation under the integral. As \(f''\) is increasing, transferring squared coefficient from a smaller coefficient to a larger one increases the expectation. Continue to the endpoint by continuity, then repeat. This proves domination by one shifted exponential with variance \(2p^2\operatorname{tr}(C^2)\). Increasing the variance further is valid by convexity.

Write \(S_x\) for the 128 by 128 matrix of rotations of \(x\), \(W=\operatorname{diag}(w)\), and define
\[
 R_w(x)=\|S_x^{\mathsf T} W S_x\|_F/\sqrt{416},\qquad
 R(x)^2=128^{-1}\sum_{\zeta^{128}=-1}|x(\zeta)|^4 .
\]
By cyclic trace and Cauchy,
\(\|W^{1/2}S_x S_y^{\mathsf T} W^{1/2}\|_F^2\le416 R_w(x)R_w(y)\).
Thus with \(A_i=\sum_b R_w(x_{bi})\), \(J=\sum_b\sqrt{R_w(x_{b0})R_w(x_{b1})}\), a sufficient variance is
\[
 v=832p^2\big((c_0 A_0)^2+(c_1 A_1)^2+2c_0c_1 J^2\big). \tag{6}
\]

For the signed lag autocorrelations \(r_d\) of `pairenergy/spectrum.md`, \(R^2=\sum_d r_d^2\) and
\[
 416R_w^2=384R^2+32\sum_{4\mid d}r_d^2.
\]
The lag weight is 416 at multiples of four and 384 elsewhere. For \(B_k=|x(e^{(2k+1)\pi\mathrm i/128})|^2\), Fourier inversion gives
\[
 \sum_{4\mid d}r_d^2=\frac1{512}\sum_{j=0}^{31}
 \left(\sum_{k\equiv j\bmod32} B_k\right)^2\le16 U^2 .
\]
The 32 group sums total \(128U\) and pair at \(j,31-j\). Therefore no group exceeds \(64U\). Also \(R\le8U\) by the same conjugacy. The legal caps \(U\le14336,\ R\le103000\) of `highcost/high.md` follow by the projection calculation rechecked in `certify.py`. For every root and nearest angle of the grid of step \(\pi/256\), the sum of absolute projections of the packed logical basis times eight, divided by \(\cos(\pi/512)\), bounds the amplitude. For the paired coordinates use \(|a+b|+|a-b|=2\max(|a|,|b|)\). The squared amplitude is at most 817667. Concentrating the total \(64U\) over conjugate representatives subject to this cap proves the stated \(R\) bound. Consequently
\[
 R_w\le \min(R,7.766U,100230).
\]

For \(x=\mu-s\), the single exponential comparison now gives
\[
 a_*^4\ \text{may be taken as}\ \mathbb E\Phi(x,v),\qquad
 \Phi(x,v)=
 \begin{cases}
 24 v^2 e^{x/\sqrt v-1}, & x\le\sqrt v,\\
 x^4+6x^2v+8x v^{3/2}+9v^2,&x\ge\sqrt v.
 \end{cases} \tag{7}
\]
Use the continuous limit at \(v=0\). Integration of the exponential density gives the formula. The next steps upper bound the expectation over the earlier witness, with the original dependencies.


## Replacing dependent cells by ordered profiles

Call \(F_Y\) a profile of a nonnegative variable \(Y\) when it is increasing, piecewise linear and concave on \([0,1]\), vanishes at zero and satisfies
\[
 \mathbb E[DY]\le F_Y(t)\qquad (0\le D\le1,\ \mathbb E D=t).
\]
All profiles here have rational knots. Their descending slopes supply the comparison variables. The profile of a sum can be the sum of the profiles. By Cauchy a profile for \(\sqrt{YZ}\) is bounded by using the least of finitely many Young expressions \((a F_Y+a^{-1}F_Z)/2\), \(a>0\). For equal profiles just use that profile. `charge.py` includes the Young lines with \(a\) chosen near \(\sqrt{F_Z/F_Y}\) at each positive knot of the two profiles. Any positive rational choice suffices. `audit.py` checks the resulting product majorant over every interval by minimizing a quadratic.

Here is why the comparison can use perfectly aligned slopes within one group. The function in (7) is increasing, separately convex and supermodular in \(x,v\). For \(x\le\sqrt v\), putting \(r=x/\sqrt v\), its \(v\)-derivatives have signs given by \(2-r/2\) and \(2-5r/4+r^2/4\), and its mixed derivative by \(3-r\), all positive. The other region is polynomial in \(x,\sqrt v\) with the same signs, and the first derivatives match at the join. The composition with \(\mu-s\) and (6) has these properties in the nonnegative arguments \(U_0,U_1,A_0,A_1,J\), because the inner maps have nonnegative first and second partial derivatives.

For a finite rational law replicate rows to equal weights, also including all profile knot denominators. Replacing two incomparable rows by their coordinatewise minimum and maximum can only increase the sum of the test by supermodularity. This process terminates since the sum over rows of the squared row sums strictly increases whenever two incomparable rows are replaced, among finitely many permutations. The result has all coordinates sorted in the same descending order. In a sorted coordinate every prefix sum is bounded by the corresponding prefix sum of the descending profile slopes. Replace that coordinate by the slopes. The right derivative in that coordinate at the old rows is nonnegative and descending by separate convexity and increasing differences. The subgradient inequality and summation by parts show that the total test cannot decrease. The derivatives are finite here, including their boundary limits. Repeat for each coordinate. This argument works for any fixed nonnegative offsets and also for an average over offsets. It applies in one coordinate to \(Y^4\) for deriving (5).

### Two successive uses of the comparison

Read the concatenation in `moving/history.hpp` with the corrected L0 radix and `law/prefix.hpp`. Count each physical index \(r+512k\) in the following half-open intervals.

| Cell interval | Letter | Input |
|---|---|---|
| [0,12288) | L, M, H | Earlier L1 response, plane \(\lfloor\text{index}/16\rfloor\bmod3\) |
| [12288,15808) | D, E | E1 partial openings, D on rows 66 through 108, E elsewhere |
| [15808,29760) | T | T1 rows 0 through 108 |
| [29760,30720) | F, B, Z | General, binary or zero suffix |

For the suffix subtract 29696. Use B on \([432,752)\cup[768,832)\), Z on \([840,1024)\), F elsewhere by `row4/rank.md` and `earlierenergy/earlier.md`. Their energy caps are 224, 0 and 14336 respectively. Replace those cells by deterministic caps before conditioning, since their actual values can depend on the L1 draw.

First fix setup and the fresh E1 point, and if desired the L1 mask supports. The E1 and T1 cells are then fixed. The remaining L1 signs are fresh. Drop other tests on the nonnegative cost by continuing the prospective draw and setting the earlier high digit to zero on invalid scalars. Apply the profile comparison to the first 24 cells conditionally. The bounds below are uniform in the fixed data. Each side contains four of each plane. Each of LM, LH and MH occurs four times as an unordered pair. Thus one common descending slope variable supplies four copies of each plane on each side and four copies of each cross profile in \(J\).

Now average over setup and the E1 point, with the same L0 draw as before. The first comparison distribution is independent of these inputs because it is a fixed upper law. Apply the profile comparison once to all the remaining terms together, at each fixed value of the first comparison variable. This allows every E1 and T1 term to be dependent. The product of the two comparison grids is valid by this order of conditioning. There is no independence claim for actual cell values.

Use at most four or at most fourteen T cells on each side according to its class, further capped by placement. For the contribution to \(J\) of TT blocks use at most the smaller of those counts and the number of TT blocks. Charge mixed blocks involving a T even if its row might be inactive. These bounds are valid since the live set is fixed before the second comparison. `charge.py` evaluates the resulting sums on each of seven layouts.

## Building the profiles

For scalar logical squares \(Y\), an upper bound \(B_j\) on \(\mathbb E(Y-j^2)_+\) gives the energy profile line \(224(j^2 t+B_j)\), by multiplying the scalar inequality by \(D\) and using the weight sum. Include \(14336t\) and take the minimum of the lines. For L, M, H and E take 7.766 times the energy profile for \(R_w\), clipped by \(100230t\). For all other spectral profiles also include that cap. `profiles.py` constructs the exact concave envelopes by retaining the lower values of these lines at all intersections.

### Earlier response

The conditional integer scalar \(z\) is a sum of independent fair signs with absolute coefficients at most four and coefficient energy \(s_0\le110\cdot31\cdot16=54560\), by `carry/argument.md`. The sign moments satisfy \(\mathbb E z^{2r}\le(2r-1)!!s_0^r\) by the termwise even moment comparison to independent Gaussians.

* For the low balanced digit \(x\), \(x^2\le32(1-\cos(\pi z/8))\) by enumeration. The mean cosine is a product of nonnegative cosines. Use \(B_0=32\).
* For the high balanced digit \(h\) use \(126976h^2\le3z^2+83776\) for \(j=0\). For \(j\ge1\), \(|z|\ge256|h|-136\). Use the minimum over \(1\le r\le30\) of \((2r-1)!!54560^r\max_{j<l\le8}(l^2-j^2)/(256l-136)^{2r}\).
* For the carried middle digit \(y\), if \(s_0\le1536\), use \(|y|\le |z|/16+1/2\) and the analogous moment test with \(16l-8\) in place of \(256l-136\), taking the lesser bound. For larger \(s_0\), expand \((y^2-j^2)_+\) at period 256. Symmetry of the signs retains the real Fourier coefficients. At frequency \(k\le16\) with nonpositive coefficient the character average is at least
\[
 \cos(2\pi\cdot4k/256)^{\lceil s_0/16\rceil}.
\]
In fact \(-\log(\cos u)/u^2\) increases up to \(\pi/2\), by integrating the increasing function \(\tan u/u\) after scaling the interval. This gives the bound for each multiplier of magnitude at most four, with the endpoint using zero. For all other terms use the absolute coefficient times \(\max_{i=1,\ldots,4}|\cos(2\pi k i/256)|^{s_0/i^2}\). For \(k=0,128\) the latter multiplier may simply be one. `support.py` uses the lower endpoint of each 32-energy interval for decreasing positive upper terms and the upper endpoint for subtracted terms, with directed integer powers from the cosine intervals of `digits/spectrum.py`. The resulting middle \(B_j\) rounded up to .001 are 21.569, 20.625, 18.183, 14.784, 10.823, 6.843, 3.512, 1.095. The program uses the unrounded upper bounds.

### Scalar openings

By `moving/points.hpp`, `shiftprice/earlier.md` and the fresh-label law, a scalar E1 opening is a fixed basis component of a multilinear polynomial over \(\mathbb F_{q^4}\) in twelve independent extension coordinates. A constant evaluates at a Boolean vertex to a single S1 coefficient of absolute value at most four, including in the suffix. Its squared digits are dominated for the hinges by the uniform balanced digit law by Jensen, since the latter has mean square 21.5. Otherwise choose a variable with a nonzero slope polynomial. Its slope is zero on mass at most \(11/q^4\) in the other variables by polynomial zero counting. Off this exception the polynomial is uniform in the extension as the variable varies, hence so is its component over the base field. A nonnegative balanced radix-16 digit test costs at most \(2^{32}/q\) times its uniform digit-grid mean by the injective representation. Thus for E the \(B_j\) are at most
\[
 \frac{2^{32}}{16q}\sum_{l=-8}^7(l^2-j^2)_+ +64\cdot11/q^4.
\]
This also proves \(\mathbb E U\le4817\) on D. T has the same upper mean using its own grid comparison.


### The D and T cells

For either D or T the bounds used are
\[
 \|(U-4816)_+\|_2\le397,\qquad \|R_w\|_2\le6827.
\]
Only T additionally uses \(\|R_w\|_8\le9729\). Each cell is compared on its own marginal after discarding unrelated tests. A zero row costs zero for all three nonnegative tests. The local fiber comparison for T is precisely the one used above (2), with one cell contained in one half.

Here is a small-rank test for D. Rows 66 through 108 contain only T0 slots. If no slot comes from an active root row the input vanishes. Otherwise choose one such slot before reading setup. The individual T0 image is uniform by `carry/argument.md`, since an active root row has a unit entry. It need not be independent of any other image. For the chosen slot its eight consecutive radix-eight planes use at most 512 native words of the same image. Enlarge the centered representatives to a full consecutive \(2^{32}\)-grid with density \((2^{32}/q)^{512}\). The ten lower balanced digits are independent uniform, and conditional on them the top digit is uniform on four consecutive values. Different native words are independent in this comparison.

For any \(d\le4\) selected distinct times among the 128 in `moving/points.hpp`, form the \(16\) by \(d\) matrix reading those times on the 16 lanes of the chosen slot. Adjoin the ones column. Its time columns use distinct logical digits at offsets \(16t+i\) of that slot, by the order in `law/prefix.hpp`. There is at most one top plane among eight consecutive planes. Expose all selected lower columns first, then all remaining lower digits, then selected top columns. The next column in each step has independent coordinates of atom at most \(1/4\) given the required earlier exposures. In particular the top columns use disjoint sets of native words and no previous lower digit has been exposed twice as a column. The span of the ones column and the preceding \(i-1\) columns has dimension at most \(i\). Solving for pivot coordinates bounds the rank-failure probability by
\[
 e_d=(2^{32}/q)^{512}\sum_{i=1}^d4^{i-16}.
\]
This test concerns the chosen columns only. There is no union over all choices of times.

A nonzero base-field linear combination of those time polynomials on good rank is nonconstant. Its Boolean evaluations at the chosen slot across the lanes are already nonconstant by the augmented rank. The slope argument for the fresh point now bounds all nontrivial character biases on their fixed common basis component by \(\eta=11/q^4\). Each cell of 128 digits in `open1` uses one row, one basis component and one plane by the width-256 layout, also checked in `certify.py`.

For completeness use the crude Fourier mass bound \(L=65536\) for a single balanced digit or its square centered by 21.5. On consecutive integer representatives the digit is a translate of a periodic staircase with period \(P=16^{a+1}\le2^{32}\) for plane \(a\). The wrap rule in `law/prefix.hpp` gives \(q\) consecutive representatives. The absolute sum of first differences per period is at most 150 for either test. Therefore normalized coefficients at frequency \(1\le k\le P/2\) have magnitude at most \(150/(4k)\) using \(2\sin(\pi k/P)\ge4k/P\). With the constant term the Fourier mass is at most \(64+75\cdot24\). Restriction of one character to the consecutive \(q\)-grid costs at most 27 in Fourier mass. Indeed the geometric sum at a new frequency is at most one and at most \(1/(2d)\) at distance \(d>0\) from the original frequency in units of the new mesh, modulo \(q\). There are at most two frequencies per unit shell, so use \(2+1+\log q<27\). These two costs multiply to less than \(L\).

On each monomial of degree \(d\) in digit or centered-square factors, compare to 128 independent uniform base-field words. Repeated positions are permitted. The good-rank error is at most \(\eta L^d\). On the bad event charge \(2e_d\) times the product of the absolute factor caps. This follows by fixing the earlier setup for the good-rank character calculation and integrating the failed-rank probability separately. The reference term uses the independent field law without restrictions. Only after summing the signed monomials of a nonnegative test enlarge that reference to the full digit grid at density \(\rho\).

On the independent digit grid, \(U=\sum w_t y_t^2\) has mean 4816 and variance 157352. Use the full centered square to bound the positive centered square. Its D comparison error is at most \(\eta(224L)^2+2e_2(224\cdot43)^2\). For \(R^2\) expand the sum of squared autocorrelations. At the physical sites the digit coefficient masses are 1 on 32 singletons and 2 elsewhere. By Cauchy each autocorrelation costs at most 416 in absolute coefficient sum, giving error at most
\[
 128\cdot416^2(\eta L^4+2e_4\,8^4).
\]

For the independent grid at a root write \(x(\zeta)=m+Z\) with \(m\) the contribution of the logical digit means \(-1/2\). Its mean squared amplitude over roots is 56 and maximum squared amplitude at most \(64\cdot56\). Each centered logical digit is a sum of four independent signs with variance \(85/4\) in total. Consequently \(\mathbb E|Z|^2=4760\), \(\mathbb E Z^2=0\). For the latter use that the physical covariance is diagonal with equal weights at distances 64, whose squared monomials cancel. Pairing the sign terms gives \(\mathbb E|Z|^4\le2\cdot4760^2\), since the three pairings count a fourth repetition three times and its contribution is nonnegative. Thus
\[
 \mathbb E R^2\le 2\cdot4760^2+4\cdot56\cdot4760+56\cdot3584 .
\]
`certify.py` multiplies the reference moments by \(\rho\), adds the D errors and even adds the T exception with the respective caps. This verifies both second-norm claims.

For T's eighth norm use the one-cell comparison of `pairenergy/spectrum.md`. Here are the arithmetic and comparison details. Adding independent uniform jitter of width one to the centered digit increases convex expectations and gives the uniform law on \([-8,8]\). A centered Gaussian of variance \(176/7\) dominates this in convex order. Indeed its absolute value density decreases from above \(1/8\), so its distribution function minus the uniform one is concave on \([0,8]\), starting at zero and ending negative. This is the derivative of the difference of the expected positive parts above a threshold. The minimum is at zero or at infinity. At zero the absolute Gaussian mean \(\sqrt{352/(7\pi)}\) exceeds four. Symmetry gives the full comparison. Apply one variable at a time to \(R^8\), a convex function as the sixteenth power of a norm. Restore the means and add independent Gaussian noise to the singleton coordinates. The physical comparison is now isotropic with variance \(v_0=352/7\) and squared mean length 56.

In the real orthonormal Fourier basis pair the two real coordinates of each conjugate pair. Let \(Z_i\) be their squared length divided by \(2v_0\), \(\lambda_i\) the analogous number for their means. The \(Z_i\) are independent in the comparison, \(\sum_i\lambda_i=56/(2v_0)\), and \(R^2=(16v_0)^2\sum_{i=1}^{64}Z_i^2\). Their generating functions are \((1-t)^{-1}\exp(\lambda_i t/(1-t))\), obtained by completing the square. Thus with
\[
 P(x,l)=\sum_{k=0}^4\frac{(2k)!}{k!}x^k
 \sum_{j=0}^{2k}\binom{2k}{j}\frac{l^j}{j!},
\]
the moment is \((16v_0)^8\,4![x^4]\prod_i P(x,\lambda_i)\). The direct polynomial expansion of \(\log P\) modulo \(x^5\) in `certify.py` checks nonnegative coefficients. Concentrating all \(\lambda_i\) on one term therefore increases the coefficient, since \(\sum\lambda_i^j\le(\sum\lambda_i)^j\) for \(j\ge1\). Include \(\rho\) and the T exception times \(103000^8\).

Finally a bound \(\|(Y-b)_+\|_r\le u\) gives \(F_Y(t)\le bt+ut^{1-1/r}\) in the sense of an admissible upper curve. For each positive rational \(a\) an upper tangent is
\[
 (b+u(r-1)a/r)t+u/(r a^{r-1}).
\]
Use \(a\) rounded up from \(i^{1/r}\) at \(i=1,2,4,8,16,32,128,1024,16384\). The profile uses the minimum of these lines and the caps and mean bounds above.

## Final integration

The \(U\) profiles give fourth norm ceilings 12056, 8563, 981, 8463, 5293, 5293, 14336, 224, 0 on L, M, H, E, T, D, F, B, Z. Use (5) and (6), then (7), (4), (1) in that order. The two slope grids contain 71 and 127 intervals. Round slopes up to integers, \(\mu+224(b_0+b_1)\) and \(\sqrt v\) up to multiples of \(1/4096\), and product masses up to multiples of \(2^{-80}\). This preserves an upper bound by monotonicity and nonnegativity, without renormalization. In the exponential branch of (7), lower the nonnegative exponent magnitude to a multiple of \(2^{-18}\), capped at 64. Write its numerator as \(4096a+b\) with \(0\le b<4096\). For arguments \(4096/2^{18}\) and \(1/2^{18}\) take the reciprocal of the positive exponential series through degree nine and round it up on the \(2^{-80}\) grid. Use those upper bounds to powers a and b respectively, rounding the intermediate products up. The phase calculation uses the reciprocal series through degree 50 without binning. Roots use integer-power comparisons and round upward. Floating-point values in logs are for inspection. All arithmetic contributing to the bound uses integers or rational intervals.

For each layout and center take the maximum of the four class bounds to the fourth power. Average with the exact counts out of 512, then take an upward fourth root. The resulting `curve.csv` uses thousandths and whole units. Convexity of the positive part and Minkowski imply convexity of the actual fourth norm as a function of center, so linear interpolation of any adjacent pair of upper bounds remains valid.
