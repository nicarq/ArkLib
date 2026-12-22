# Conditional estimate for four carried outputs

Use the [shared setup](../../historymass/README.md#experiment), [response charge](../law.md) and [digit convention](../carried/README.md). All paths starting with `pooledcost` are relative to the research root. The arguments below concern the one prospective raw L2 draw with its original distribution, before its pass test. Across earlier stops all charges are zero. None of the calculations estimates a conditional law by dividing by a small probability of reaching the prefix.

## Hinge and packing

Fix the entire S2 prefix. Write a packed channel of the earlier response as the 30 vectors of integers $x_b$ at $1024 b+p$, with $0\le p<1024$ and $x_b(i+128)=-x_b(i)$. For each block take the first $2^{98}$ colex subsets of size 31, uniformly, and use independent fair signs on the selected sites. The block choices are independent of each other. All channels see the very same choices. Use
$$
 z_i=\sum_{b,s\in B_b}\epsilon_{bs}x_b(i-s),\quad
 d(v)=((v+8)\bmod16)-8,\quad
 f(v)=d((v-d(v))/16)^2.
$$
We have $|z_i|\le14880$, so these integer expressions extend through failed L2 decompositions without field wrap. The channel energy is $M=\sum_i w_i f(z_i)$ with $w_i=2-1_{4\mid i}$ and $\sum w_i=224$. In physical column $j$ the middle pair uses $p=171(j-1)\bmod512$ and $p+512$. A convex price of their sum is bounded by the average of the prices with twice either one. This inequality also holds conditional on every other component on that draw.

The conditional target for one side is
$$
 b(t)=\mathbb E_m[(2M-224t)_+]/224.
$$
Combine the four positions $i+32j$ for $0\le j<4$, first at $i<32$ with probabilities $w_i/56$. Jensen bounds $b(t)$ by the expectation of $(\sum_j f(z_{i+32j})-2t)_+/2$. Reduce each coordinate to its centered representative modulo 256 and denote the absolute values by $a_j$. The two sign choices have larger score on the positive member or tie. Global sign reversal preserves the law. Adding the two reversed hinges and aligning the larger values gives the bound by
$$
 G_t=\tfrac14\sum_{\sigma=\pm1}
            (\textstyle\sum_j f(\sigma a_j)-2t)_+ .
$$
This is `PooledCost.QuarterTurns.align` with the same combined total and each original sum bounded by the aligned larger one. Signed turns permute the magnitudes. Thus the average of this function can equivalently use all 128 translations with weights $w_i/224$. This equivalence does not require a shift-invariant support distribution.

For $s=0,4,\ldots,124$ the opposite pairs have the conditional bounds in `pooledcost/carried/pairbands.json`, proved in that directory's `middle.md` and `bands.py`. For both signs the map $a\mapsto f(\sigma a)$ on $0\le a\le128$ is nondecreasing. If $a\le b\le c\le d$, then pairing $(a,d),(b,c)$ minimizes the sum of two pair hinges for each sign. Indeed the new pair sums have the same total and the larger is no greater than the prior larger sum. Consequently we can use the same bounds on
$$
 H_s=\tfrac14\sum_{\{u,v\}\in\{\{a,d\},\{b,c\}\}}\sum_{\sigma=\pm1}
    (f(\sigma u)+f(\sigma v)-s)_+,
$$
counting both pairs even if equal. They apply to $G_s$ as well since $G_s\le H_s$.

## Projection geometry

The 32 quartets of each block have the two forms of `pooledcost/carried/middle.md`, 16 of each up to signed turns,
$$
 (a,b+c,d,c-b),\qquad(a+b,c+d,d-c,b-a)
$$
with the four integer inputs in $[-8,8]$. The 167,042 cases checked in `certificate/audit.py` have magnitudes at most 16, squared norms at most 384 and 512 respectively, and lag-32 inner products in $[-256,256]$ per quartet. Let $U=\sum_b\|x_b\|^2\le430080$, $J$ the signed shift by 32, and $r=|\langle x,Jx\rangle|/U$. Thus $rU\le245760$. Take $r=0$ if $U=0$.

For an integer label $k=(a,b,c,d)$, use $h=\sum_{j=0}^3 k_j J^j x$ over all sites and blocks. If the lag is negative, flip the alternating coordinates of the label. This preserves the signed permutation multiset and every absolute cap. Write $g=\sum k_j^2$ and $z=ab+bc+cd-da$. The signed shifts give the Gram hypotheses of `QuarterTurns.project` and `correlation`, since $J^4=-I$ and the lag-64 pairing vanishes. In particular
$$
 2r^2\le1,\qquad E=\|h\|^2=U(g+2rz),\qquad
 |\langle h,Jh\rangle|=U|gr+z|.
$$
The last identity follows by expanding the same Gram products or by multiplying by $(J+J^*)/2$, whose square is $I/2$. At a single block the projected energy is at most $14336g+16384|z|$. The amplitude cap $K$ is 16 times the sum of the two largest absolute labels. The linear functions reach their extrema on corners of the box above. The program checks the corners, all signed turns and all needed label orientations.

There is a further restriction on the energy in a translated set of seven consecutive sites of each block. Such a set uses distinct residues modulo 32 in that block. Let $A=(J+J^*)/\sqrt2$, so $A$ is a symmetric involution. If $P$ projects onto these sites, $PAP=0$, so the ranges of $P$ and $APA$ are orthogonal. For $v=h\pm Ah$ we have $Av=\pm v$, whence $2\|Pv\|^2\le\|v\|^2$. These are precisely the two hypotheses of `PooledCost.LagWindow.window` with $B=\langle h,Ah\rangle$. Therefore
$$
 \frac{\|Ph\|^2}{E}\le\rho_0
 =\frac{1+\sqrt{1-2((gr+z)/(g+2rz))^2}}2.
$$
Use the bound 1 when $E=0$. The signed quotient is nondecreasing because $g^2\ge2z^2$. In each bin the program finds a lower bound for its absolute value by choosing the nearer-zero endpoint or zero if the numerator changes sign. A nonpositive endpoint denominator gives the fallback 1.

## The exact colex profile

Write $c(a)=\cos(\pi a/128)$. At a fixed translation the characteristic of the label projection equals the product over the 30 blocks of the expectations of $\prod_{s\in B_b} c(h_{b,i-s})$. The actual masks provide independence between blocks. To compute a single expectation, introduce auxiliary independent signs of means equal to these cosines. This is a multilinear identity, valid for negative cosines too.

At a deterministic sign vertex, expand the initial colex interval in complete layers. A layer $(n,k)$ chooses any $k$ from the first $n$ positions, with the preceding larger boundary positions forced. Its signed sum on $j$ negative free entries is $\sum_u(-1)^u\binom ju\binom{n-j}{k-u}$, times its forced signs. In `phasegrid.py`, `rows` builds the exact minimum and maximum before site 121, indexed by the number of negatives. Adding a boundary multiplies the preceding subtotal by its sign and adds the new free-layer sum. A nonboundary site only updates the count. This recurrence preserves extrema, including when the order reverses. The final three layers at 121, 122 and 126 are explicit. Track $(j,a,b,q,d)$, the negative counts on sites $0\!:\!121,121,122,123\!:\!126,126$ with right endpoints excluded on ranges. Put $n_-=j+a+b+q$. Site 127 never occurs.

For $n_-\le63$, `upper_shape` checks a bound on the absolute vertex value by
$$
 (1-\alpha)r_0^j r_1^a r_2^b r_3^q r_4^d+\alpha
$$
for each tabulated positive profile. For the signed lower bound first average site 126 with negative probability $p$. If the count is at most 63, `lower_shape` checks the two endpoint mixtures at $p=0,p_0$ and pays a slope above $p_0$ checked at 1. The resulting lower bound is
$$
 (1+\alpha)r_0^{n_-}(1-(1-r_0)p)-\alpha-\beta(p-p_0)_+ .
$$
The extrema at the two signs of 126 are paired in reverse order because only the forced tail changes sign. Both endpoint checks and linear interpolation hold for every realization below 126. Here $p_0$ is one half or three fifths. The lower affine part at $n_-\ge64$ is nonpositive by an explicit check.

For $n_->63$ the absolute vertex value is at most $.617^{126-n_-}$, checked against the same exact extrema. Pay this additively for both bounds. After averaging the auxiliary signs the product of the factors $1-.383(1-p_s)$, where $p_s=(1-c(h_{b,i-s}))/2$, is at most $\exp(-.383\sum_{s<126}(1-p_s))$. The function $x\mapsto\cos(\pi\sqrt x/128)$ is convex decreasing through $128^2$, by the sign of $\sin t-t\cos t$ on $[0,\pi]$. If $E_1$ bounds total energy from above, take
$$
 a=\min(K,\lceil\sqrt{\min(E_1,14336g+16384|z|)/126}\rceil).
$$
For $K\le128$ Jensen makes the reverse error at most $\exp(-.383\cdot126(1+c(a))/2)$ per block. For the site-126 slope use $v=\max_{1\le t\le K}((1-c(t))/2-p_0)_+/t^2$. Its weighted translation average over all blocks is at most $\beta v E_1/112$ since each squared site appears once with weight at most two.

The profile product averages to a product of factors $1-(1-r)(1-c(h))/2$. For each cap and rate the script checks a Gaussian upper or lower comparison at every integer amplitude, using the exact trigonometric enclosures of `pooledcost/coupled/middle/angles.py`. The exponents have denominator $10^8$. Floating logarithms only propose integers. `PooledCost.SignedBlockProduct.upper` and `lower` combine the blocks with a **single** affine correction and the sum of the additive errors. Their assumptions hold since the product proxies lie in $[0,1]$, each characteristic has magnitude at most one, and all error terms are nonnegative. For $K\le64$ all conditional factors are nonnegative. For $K<64$, Jensen over the actual colex supports and translations also gives a direct lower exponential from the inclusion-weight bound $54.408/224$, checked from all 30 layers.

## Averaging the seven exceptional weights

For each upper profile let $a$ be the regular rate and $d_j=a-a_j$ the seven nonnegative deficits at 121 through 127. Rates here include the denominator. At translation $i$, let $A_{ij}$ be the projected squared norm at that shift over all blocks. The product proxy is bounded by
$$
  \exp[-E(a-\sum_j d_j A_{ij}/E)].
$$
Take $E_0>0$ a lower endpoint and replace only the first occurrence of $E$ by $E_0$, increasing the expression. For zero lower endpoint use one. Write
$$
 \rho=\min(\rho_0,\max(1/16,7\cdot30K^2/E_0)).
$$
Then $\sum_j A_{ij}/E\le\rho$. Convexity gives an average of $H_0=e^{-a E_0}$ and $H_j=e^{-(a-\rho d_j) E_0}$ with weights $A_{ij}/(\rho E)$ on the latter. Each squared site sees every deficit at a translated weight. Hence the average upper bound is
$$
 H_0+\max_q\frac{\sum_j w_{q+j}(H_j-H_0)}{224\rho}.
$$
Every weight on $H_0$ is nonnegative since $224\rho\ge14$. This remains valid using a larger rounded value of $\rho$.

There is a second chord. Maximize $\sum d_j u_j$ over $0\le u_j\le30K^2/E_0$, $\sum u_j\le\rho$, by filling the largest deficits first. Let $D_0$ be this upper bound rounded up. The average deficit is also at most $B=\max_q\sum w_{q+j}d_j/224$. The chord from 0 to $D_0$ gives the alternative upper
$$
 H_0+\min(1,B/D_0)(e^{-(a-D_0)E_0}-H_0).
$$
With $D_0=0$ only the baseline is needed. Take the lesser bound before applying the common affine correction and the reverse errors. Every upper and lower choice is computed for each signed label before averaging.

## Angular inequalities

For each of the 104 sorted nonzero labels with $K\le128$, let
$$
 F_k(a_0,\ldots,a_3)=\frac1{24}\sum_{\pi\in S_4}\prod_{j=0}^3 c(k_{\pi(j)}a_j).
$$
By the product-to-sum identity this is also the average of the single projected cosines over the 384 signed permutations, including multiplicities. It depends only on the sorted magnitudes, and its conditional mean is bounded from both sides by the preceding computation. A pointwise upper
$$
 G_t\le b+\sum_s\mu_s H_s+\sum_k\lambda_k F_k
$$
uses arbitrary signed $\lambda_k$ and nonnegative $\mu_s$. The signs here belong to the identity and do not randomize the actual response.

The file `certificate/witnesses.txt` contains the integer candidates in units of $1/W$ with $W=10^6$. The first five integers identify the knot and the full search box. The next 32 are the hinge coefficients, and the rest follow the key order in `phasegrid.py`. The search process can be discarded. The program `angular.cpp` bounds the residual on all $\binom{132}4=12,082,785$ sorted magnitudes per candidate. Its scale is $24WS$, $S=10^7$. The trig values are rounded from scale $10^{14}$, with absolute error below $1/S$. Each product is within $4/S$ by telescoping since all factors have magnitude at most 1. In the integer contraction, the terms after the first two factors are collected by the last two labels and truncated in coefficient units. A second truncation follows the third factor. With $D=9$ possible labels the total additional integer error is at most $(D^2+D)S$. Thus if the maximum computed residual is $b_0$, take
$$
 b=\frac{b_0+96\sum|\lambda_{\rm int}|+(D^2+D)S}{24WS}.
$$
The added hinge terms have integer coefficient $6S$ times their recorded weights. The first two-factor products use 128-bit arithmetic. The bound $\sum\mu_{\rm int}+\sum|\lambda_{\rm int}|\le220W$ keeps the rest in signed 64-bit range. In particular the absolute Fourier contraction is at most $24\cdot220WS+(D^2+D)S$, and the hinge magnitudes before scaling are at most 128. The audit independently reevaluates every maximizing tuple with the original $10^{14}$ cosines.

The phase table is in outward millionths. With $p$ the sum of the coefficient times its matching table value in integer units, use $b+p/10^{12}$. Negative coefficients take lower endpoints. The output of `combine.cpp` is rounded up in units $1/(224\cdot10^6)$. The bin endpoints are integers in energy and thousandths in lag fraction, up to 430250 and .708. All possible $(U,r)$ in the physical domain are covered. A bin with lower endpoints $u,r_0$ can be omitted when $u r_0>245760$. The independent audit verifies all grid coordinates and pair prices and checks a sample of projected and symmetric prices with rational arithmetic. The primary calculation checks the complete grid.

The exponential implementation splits the nonnegative numerator into base-256 digits. For each shifted digit the earlier rational alternating series at one sixty-fourth of the exponent, followed by six squarings, gives outward bounds at scale $10^{14}$. Products are then rounded in the required direction. Beyond exponent 40 use zero and one at that scale. Integer square roots are checked on both sides. Neither the floating optimization nor a floating exponential is needed to trust a bound.

## Small energy by directed moments

For the same one-side hinge one can start again before aligning the signs, using unwrapped raw quartets. The following argument bounds the actual hinge directly. Let $m_j=\sqrt{f(z_{i+32j})}$ and $d_j=(16m_j-8)_+$, so $d_j\le |z_{i+32j}|$. The pointwise inequality follows from the balanced carry and is also checked at every possible integer input. Take a deterministic convention for signs of zeros.

Modulo global reversal the eight sign patterns split into four with one disagreement along the negacyclic cycle and four with three. A signed turn moves the single disagreement to the joined endpoints. In the other class, flip alternating signs first. For a pattern choose a projection of magnitudes $(u,v,v,u)$ matched to its signs in this order. On that pattern the absolute projected value is at least $u(d_0+d_3)+v(d_1+d_2)$. Its total projected square energy is
$$
 E=U\{2(u^2+v^2)\pm2r(2uv+v^2-u^2)\}.
$$
The sign switches classes when the original lag is negative, and the two sums remain the same. No probability of the sign pattern is assumed.

For $1\le h\le14$ the program computes the largest ratio
$$
 A_h=\max_{m_j\in\{0,\ldots,8\}}
 \frac{(\sum_jm_j^2-2t)_+}{2[u(d_0+d_3)+v(d_1+d_2)]^{2h}}
$$
over positive numerators. If a positive numerator can have a zero denominator that direction is dropped. Multiplying by the unrestricted $2h$-th moment of the projected raw output bounds the expectation on the chosen sign pattern, by nonnegativity.

Any $j$ prescribed positions of one support are included with probability at most $F^j$ for $F=123/500$. Moving a prescribed position to a smaller unused position cannot reduce the count, by swapping into the left-compressed initial colex segment. For the smallest $j$ positions count $\sum_{n,k\ge j}\binom{n-j}{k-j}$ over the complete layers. The script checks all $1\le j\le31$, and larger counts vanish. Independence of the 30 supports gives the same bound for any specified block-site set.

Conditional on the sites, each sign contributes a factor $\cosh(a x)$ for its amplitude $a$. Expand in $\cosh(a x)-1$, with nonnegative coefficients, and apply the inclusion bound. For every needed degree the rational check gives
$$
 1+F(\cosh x-1)\preceq
 \exp(Fx^2/2+F(1-3F)x^4/24)
$$
coefficient by coefficient. The full projected moment is therefore bounded by
$$
 (2h)!\,[x^{2h}]\exp\{F E x^2/2+F(1-3F)K^2 E x^4/24\},
$$
using $\sum a^4\le K^2 E$. The two-term recurrence in `conepack.py` computes its numerator with denominator $500^h$. Take an upper energy endpoint for each direction and class. Minimize the product of this moment and $A_h$ over the listed directions and orders, multiply by four in each class, then add the two classes. This comparison uses no higher joint support probabilities than those actually checked.

## Taking the envelope

In every bin take the minimum of the angular bounds, the two-position bounds, the previous universal bounds from `pooledcost/carried/bands.json`, and the directed bound when the upper energy endpoint is at most 20000. The old terminal row also covers all lower energies by the earlier proof. Include zero at 128. The function of the threshold is convex, so all chords between certified knots are valid. The lower convex hull with rounded-up intermediates gives a valid bound at every knot. Take componentwise maxima over bins for uniform prices. For the improved tariff one may instead retain the energy class of that doubled side throughout each convex comparison, then maximize over the classes. No energy class is assumed likely.


## Several thresholds on the same quartet

For 37 lists in the certificate let
$$
 w_j=(j-l+2)^d\quad(l\le j\le h),\qquad w_j=0\quad\text{otherwise}
$$
where $d\in\{0,1,2\}$ and $1\le l\le h\le31$. The key in [witnesses.txt](certificate/witnesses.txt) is $10^4d+100h+l$, always above 127 for the keys used here. On each sorted output tuple use the single objective
$$
 G=\frac{\sum_j w_j G_{4j}}{\sum_j w_j}.
$$
This is an average of already sign-aligned upper bounds. Apply the angular proof with one set of coefficients for G, using an upper ceiling when dividing by the total weight in [angular.cpp](certificate/angular.cpp). In [combine.cpp](certificate/combine.cpp) multiply back by the same total before the final upward rounding. The resulting table supplies bounds on $\sum_j w_j\,\mathbb E(2M-896j)_+$, in millionths of a physical energy unit. These are simultaneous weighted tests on the one raw distribution.

In [classes.py](certificate/classes.py) classify each closed calculation bin by the lower energy endpoint, using cutoffs 15000, 22000, 34000. Split the last class on the lower lag endpoint, using cutoffs .625 and .690. In each class take maxima separately for the individual knots and for the weighted inequalities. On each bin a weighted sum of individual bounds is a second option for that same weighted test. The classes partition calculation bins. On a boundary either valid bin can be used. Taking all 37 weighted tests from the one class of a bin therefore gives compatible upper bounds. No maximizer of one test must maximize another.
