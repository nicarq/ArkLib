# An upper comparison for the 240 opening cells on every fixed root

Keep the original ideal law, fresh labels, repeated setup addresses, ordinary query and corrected direct fp32 schedule of residualrank/response.md. Paths in the research tree refer to archive revision bb6b6699e62c8eff258f879c5868e3b03209b3de. The proof size stays at 73,231 planning bytes.

## Claim

Write $q=2^{32}-99$, $F=\mathbb F_q$, $K=\mathbb F_{q^4}$ and $\rho=(2^{32}/q)(1+9/q^3)$. Define a scalar $d_*$ on $-8,\ldots,7$ by mass $\rho/16$ at each nonzero digit and the remaining mass at zero. Let $U_*=224d_*^2$. This has nine possible outcomes, maximum 14336 and mean $4816\rho<4816.000112$.

For every admitted root and ordinary query fixed before the draws, there is an exceptional set of reached prefixes of selected joint probability below $2.04\cdot10^{-10}$, or **0.204 ppb**. Off that set, for each of the 240 L2 partial-opening digit cells of energy $U_j$ and every increasing convex $f$ on $[0,14336]$,
$$
 \mathbb E_{\rm point}[f(U_j)\mid h_2]\le\mathbb E f(U_*).
 \tag{1}
$$
Here $h_2$ precedes the common fresh L2 opening point. The bound also holds after fixing a prospective L2 mask set independently of that point. Neither activity nor rank of the root enters the claim. For the 24 cells in columns 96 through 119 alone, the exceptional cost is below $2^{-110}$. It does not follow that 128 digits within one cell are independent. Using 128 independent samples in place of the single $d_*$ could understate upper tails.

## From a vertex to a scalar

Use the endpoint formula of excess/argument.md and moving/points.hpp, function tracePartials. At a fixed prefix write $s_h$ for the 1,024 packed vertices of one block of S2. The E2 output is the $K$-multilinear extension with these vertices. At physical coordinate $i$ the scalar projection either has a nonconstant $K$-polynomial before the final $F$-functional or is constant. The shared point argument of excess/argument.md gives bias at most $9/q^4$ for every nonzero scalar frequency in the first case. In the second, all 1,024 vertices have the same physical coordinate $c$, which equals the scalar projection itself. To justify the dichotomy, represent the $F$-functional $x\mapsto (x s_h)_i$ on $K$ as $\tau(a_hx)$ with a fixed nonzero $F$-functional $\tau$. If two $a_h$ differ, a Boolean edge differs and averaging in that direction leaves only zeros of a nonzero slope of degree at most nine. If all $a_h$ agree the scalar is constant.

In the nonconstant case Fourier inversion gives maximum atom $1/q+9/q^4$. No digit value has more than $2^{28}$ field preimages because the canonical balanced eight-digit encoding is injective. Thus any nonzero digit has probability at most $\rho/16$. This gives ordinary stochastic domination of its square by $d_*^2$. In the constant case we will show $|c|\le4$ outside the prefix exception. The constant scalar's digit squares are then at most 16, covered in increasing convex order by $d_*^2$ since its mean is at least $43/2$.

Packing turns one opening cell's energy into $\sum_i w_i d_i^2$ with weights one at multiples of four and two otherwise, totaling 224. Apply Jensen with weights $w_i/224$ before using each single-scalar comparison. This proves (1) once large constants have been excluded.

## Blocks 0 through 11

Choose any complete L1 response column contained in the block. Each column contributes 48 cells, three digit planes of 16 cells. The 12 choices in all_openings.log use the offsets of moving/history.hpp. All 16 packed copies in each of the three planes must have the same physical coordinate $c$ if that coordinate is constant in the block.

Let $z$ be the original 2,048-entry integer L1 response in the chosen column. Each scalar of a packed cell is either one logical coordinate or the sum or signed difference of two. Denote the corresponding linear functional on 128 consecutive entries by $L_i$. Reconstructing the three balanced radix-16 digits on a pass gives
$$
 L_i(z[128t:128t+128])=273c,\quad 0\le t<16 .
$$
The interval notation here includes position $128t$ and excludes $128t+128$. The bound $110\cdot31\cdot4<q/2$ justifies integer arithmetic. If $|c|\ge5$, any convex combination of the sixteen left sides has magnitude at least 1365.

### A weighted average of those 16 tests

Take the first eight weights proportional to
$$
 (233759,78931,48605,36117,29641,25980,23943,23023)
$$
and the last eight in reverse order, normalizing by 999998. Let $w$ denote the resulting unit-sum vector. Its negacyclic autocorrelations satisfy
$$
 \sigma=\sum_{k=0}^{15}\left|\sum_{t=0}^{15}
      w_t w_{(t+k)\bmod16}(-1)^{\lfloor(t+k)/16\rfloor}\right|
 =134396950564/999998^2<.1344 .
$$
In particular convolution by $w$ or its transpose on a real length-16 negacyclic lane has squared operator norm at most $\sigma$. The Gram matrix has absolute row sums $\sigma$.

Fix the setup and S1 before the L1 masks. One L1 source slot of 2,048 integers in $[-4,3]$ contributes through 128 signed shifts by multiples of 16, with 31 chosen by colex support. For any logical coordinate $\ell$ of a 128-entry chunk, its sixteen readings at indices $128t+\ell$ in $z$ all belong to the same stride-16 lane of length 128. For shift $s$ the input position in that lane is $8t+\lfloor\ell/16\rfloor-s$ with negacyclic signs. As $s$ runs through one residue modulo eight, the weighted test runs over all sixteen negacyclic translates on the corresponding residue of that input lane. For the eight residues the input subsequences partition the lane. Consequently the 128 coefficients multiplying the 128 candidate mask signs have squared sum at most $\sigma\cdot128\cdot4^2$. The same statement with $4$ replaced by $8$ holds for the sum or difference of two readings by the Euclidean triangle inequality. Their individual magnitudes are at most $B=4$ and $B=8$, respectively, since the weights are nonnegative and sum to one. The difference bound includes opposite signs from crossing a negacyclic boundary.

### Probability of a large constant

Take $\theta=.044$, $H=\cosh(B\theta)$. Decompose the first $2^{98}$ colex supports into segments with $k$ choices among the first $n$ positions and $31-k$ fixed positions. For each segment, integrate signs, use the chord for $\cosh(\theta\sqrt x)$ on $0\le x\le B^2$ and the elementary symmetric mean bound of carry/argument.md. The contribution of one S1 slot to the moment generating function is at most
$$
 J_B=2^{-98}\sum_{(n,k)}
 \binom nk H^{31-k}
 \left(1+(H-1)\min(1,128\cdot.1344/n)\right)^k .
$$
The masks are independent between the 110 source rows, even though the same mask in a row acts on every column. The probability of $|c|\ge5$ at a specified coordinate on a passing proposal is at most
$$
 p_B=2\exp(-1365\theta)J_B^{110}.
$$
This uses the necessary test on the integer average without conditioning on passing. The integer checker gives $p_8<1.758\cdot10^{-13}$ and $p_4<10^{-20}$. The total raw cost for these blocks is at most $12(32p_4+96p_8)$.

## Blocks 12 through 15

Each block contains all 32 small packed cells of one E1 row, with indices $0,32,64,96$ respectively. By moving/points.hpp, function nextPartials, that row before digit encoding consists of 128 elements of $K$, each with four $F$-coordinates. Each of the four coordinate vectors is digitized on eight planes, with the width-256 interleaving of law/prefix.hpp. The same linear functional $L_i$ is therefore applied on each plane of each of the four vectors.

A common nonzero packed constant $c$ would imply an evaluation of the $K$-linear combination $L_i$ of the 128 E1 entries equal to
$$
 \left(1+16+\cdots+16^7\right)c\,(1,1,1,1)
$$
in the extension basis. This target is outside $F$ for every nonzero $-16\le c\le16$. The multiplier is a nonzero field element. Given the input S1, the polynomial for that combination in the twelve fresh E1 coordinates has degree at most twelve and takes values in $F$ at Boolean vertices. Hence it cannot be identically equal to the target. The probability of the equality is at most $12/q^4$. Sum over the 32 candidate nonzero integers, 128 coordinates and four chosen rows, before imposing any later stops. No rank of the E1 projection is needed.

## Blocks 16 through 29

For $b=16,\dots,29$ use the second half of row $4+8(b-16)$ of T1. The last choice is row 108 in block 29. If that row is inactive all 64 cells of this half are zero. Otherwise its good local projection is uniform by shifts/argument.md at exception cost at most $2^{-289}$. On the comparison grid for its 1,024 words the 64 cells use disjoint logical digits. A specified physical coordinate in one cell has maximum atom at most $1/16$ by fixing all but one of its singleton or paired inputs. For one coordinate the probability of any common value over the 64 cells is thus at most $33\cdot16^{-64}$ by union over integer values. Sum over 128 coordinates and multiply the grid test by $(2^{32}/q)^{1024}$ on each of the 14 marginal comparisons. The surjectivity exception is charged once per chosen half.

## Joint fee

With $T=251/250$ covering first-passing L0 and L1 and with the earlier restrictions dropped on nonnegative tests, the union costs at most
$$
 e=T\left[12(32p_4+96p_8)
 +4\cdot128\cdot32\cdot12/q^4
 +14\left(2^{-289}+128\cdot33(2^{32}/q)^{1024}16^{-64}\right)
 \right]<2.04\cdot10^{-10}.
$$
The same ceiling covers a single raw draw per level. The E1-only charge is below $2^{-110}$.

## Direct use in the original pooled response

Fix a prospective L2 mask draw before opening. In every column $j$ let $b_j$ be the actual image, low, middle and high energy, plus **224 in columns 80 through 271**. The [binary-cell bound](../columns/argument.md#what-remains-in-a-column) follows from the packing identity, since each logical bit contributes at most its weight and the weights sum to 224. The binary cells include digits of a linear function of the opening, as in [the response construction](../law/response.hpp#L51-L55). Their actual energy can depend on the same point. The [replay](point.cpp) exhibits binary energies 196 and zero for two different points with the other inputs fixed.

Put $U_j=0$ in columns 240 through 511. Then $E_j\le b_j+U_j$ in all 512 columns, and the $b_j$ are fixed when averaging over the point. Monotonicity gives $C(E_j)\le C(b_j+U_j)$. In the columns with $U_j=0$ use $C(b_j)$. On the first 240 columns take any nondecreasing convex majorant $F_j(x)\ge C(b_j+x)$ of the original ascending table on $0\le x\le14336$. For example use a polygonal convex guide through upper step values, as in score/tariff.py. Let
$$
 A_*=\sum_{j<240} F_j(U_*)+\sum_{j\ge240}C(b_j).
$$
Use the **same** scalar $d_*$ in every one of the 240 summands. For any threshold $z$,
$$
 \mathbb E_{\rm point}\left(\sum_j C(b_j+U_j)-z\right)_+
 \le \mathbb E(A_*-z)_+ .
 \tag{2}
$$
To prove it first absorb the fixed columns into $z$. Choose individual thresholds $z_j$ totaling the adjusted threshold. The left side is covered by the sum of the individual positive parts, each bounded by (1). On the reference side choose the $z_j$ between the two adjacent vectors of prices where the sum crosses the threshold. Interpolate all components by the same fraction. Then the reference summands all cross together, so the sum of individual positive parts equals the pooled positive part. Outside the price range assign the extra difference in the same direction, keeping the common sign. This proves (2). No actual independence or ordering of cells is required.

For $P$ take $z=a=\alpha V$ in (2) and cap the resulting expectation at $S-a$. Use zero on the disabled branch and when the coefficient proposal fails. Other point-dependent stops may be dropped. Average this bound on the **actual** L2 mask draw, then use it in place of $\mathbb E_{\rm raw}P$ in $D$. For $D_0$ take $z=(\alpha+\beta_0)V$ and cap at $(S-z)_+$ before dividing by $S$. On the exceptional prefixes add at most $5\gamma S e/g$ for the original $D$ and $e$ for $D_0$. Thus (2) eliminates the common point from both diagnostic upper bounds, at the cost of a potentially conservative one-scalar price. It leaves the earlier setup and shared-mask expectation. There is no small unconditional constant for the full response established here.

A hybrid bound may keep the sharper moment estimates on all 216 previously projected columns. For each such column use any point-independent intercept plus a nonnegative residual. Pull the residual out of the pooled positive part by its unit Lipschitz inequality. Apply (2) only to the remaining 24 columns, with all intercepts and fixed-mask prices included in the threshold. The scalar comparison for these 24 needs only the E1 exception above. This step cannot condition on the actual opening energies of the other 216 columns.

## Checks

[AkitaOpenings.common_point](PooledOpenings.lean) proves the finite comparison at the last step of (2). Its hypotheses require nonnegative input weights, an ordered family of reference price vectors and a positive-part comparison in each coordinate at every real threshold. Apply it to the 240 summands with the opening-point weights on the left and the nine ordered reference energies on the right. Equation (1) applied to $u\mapsto(F_j(u)-t)_+$ supplies the last hypothesis. The two sides may have different supports. [The audit](axioms.log) records the dependencies of all six Lean results.

Run `bash pointcost/check.sh` from the research directory with the archived Lean toolchain and Mathlib packages. The script also runs `all_openings.py` and `opening_controls.py` with bytecode disabled and the absolute archived research directory as sole argument. The former checks the actual schedule, placements, first-passing factor in the joint charge, tilted digit law and upper bounds using rational arithmetic. It bounds the hyperbolic cosine by a positive Taylor sum with a geometric remainder and bounds the negative exponential by the reciprocal of a positive Taylor sum. The independent control checks all eight strided Gram matrices, the colex segment partition up to length nine, the mask bound with 72-digit decimal arithmetic, every packing readout, and a finite comparison of all tested couplings of three four-point price distributions. Uniform weights in the 16-position test fail the same numerical threshold. This is a written probability proof with finite arithmetic checks.
