# A parity bound over honest setups

## Claim

Use the [single shared ideal setup and corrected schedule](../response/response.md#experiment). Fix an admitted root $M$ and an ordinary query independently of the setup and honest coins. Write $I$ for reaching the L2 search. At such a prefix, $C_r$ is the [low parity correction](support.md#the-parity-correction) in physical pair $r,r+512$ for **one fresh prospective** L2 mask vector $B$. Put
$$
  \mathcal E=I\land\{\max_{0\le r<512}\mathbb E_B C_r^4>134000\}.
$$
The inner expectation uses all supports. The outer probability uses the earlier setup, actual first-passing draws and stops. The following bounds concern just this one part of the source estimate.

| Sufficient root condition | Pairs of cells used per $r$ | Upper bound on $\Pr[\mathcal E]$ |
|---|---:|---:|
| [Periodic](../unseen/argument.md#claim-and-scope) with $p=1,2,4,8$, rank at least $\lceil p/2\rceil$ in both factors | 3 | $6.49\cdot10^{-12}$ |
| Late columns 1,408 through 2,559 have rank 1,024 in each big factor | 4 | $4.54\cdot10^{-18}$ |
| The [two-type or repeated-band matrix](../response/fixture.py) | 5 | $3.17\cdot10^{-24}$ |

The periodic case here does not need nonzero anchors. The two-type case here permits any fixed ordinary opening. The earlier **300-image** estimates retain their own hypotheses, including the opening condition on that example. The late-rank condition holds for the separate example because its late columns include the all-ones vector and that vector plus each standard basis vector. It need not hold for a general admitted root.

## Local comparison before exposing T1

Set $q=2^{32}-99$, $F=\mathbb F_q$ and $R_n=F[X]/(X^n+1)$. Fix the earlier setup-independent coins and use one proposal per level through L1. Keep the response passes needed for the digits. Expose $T_0=MU$, the ordinary L0 response relation, B0, D0 and their binary chains, as in [the observation order](../response/response.md#which-observations-matter). No T1 values are part of this observation. These measurements fix $S_1$ including its suffix. On an attained observation the tape $U$ is uniform on an affine space, since each measurement is affine once the earlier ones are fixed. A surjective projection of $T_1=S_1U$ on the variation space gives joint uniformity on the selected rows. Ignore further stops when bounding a nonnegative loss.

In the [source assembly](../moving/history.hpp#L158), each T1 row occupies 128 small cells beginning at 15,808 for row zero. For $24\le b\le28$ take the two cells of block $b$ at $r$ and $r+512$. Their row numbers are
$$
    \left\lfloor(1024 b+r+512i-15808)/128\right\rfloor,\quad i=0,1.
$$
The ten rows start at 68, 69, 70, 71 or 72 and advance by four. Each lies between 66 and 108. They are distinct modulo 11. Each selected cell reads one digit plane from 128 different raw words in one row. The comparison below needs joint uniformity only on the selected $2s$ rows for a **single** $r$. Other cells and other pairs can depend on them.

### Periodic roots

Use the [periodic rank and repair argument](../unseen/argument.md#step-1-entropy-in-t1). Except on mass below $2^{-4083}$, in each CRT factor the span of the rotations of the length-$11p$ string by 256 has dimension at least six. Advancing by 1,024 generates the same rotations since both shifts have order 11. The first six successive rotations with that step are independent. An earlier dependence would express the last in terms of predecessors, and iteration would span the orbit by at most five vectors. The initial rotation is immaterial. Columns 88–175 contain a whole period. Vary them with the cited corrections at offset 616 and on late columns. This allows all values of the six rows for blocks 24–26 in both factors.

### Late columns of full row rank

Here all T0 rows are jointly uniform. Vary the big addresses $32,\ldots,255$ and restore T0 by a fixed linear right inverse on late addresses. This does not touch the binary measurements. To hold the remaining ordinary measurements fixed costs at most $9\cdot511+2047=6646$ scalar constraints on these variations. Their coefficients depend only on the fixed inputs and coins and the T0 rows with index modulo 128 in $\{2,\ldots,23\}$. Indeed each B0 multiplier on address $j$ uses row $\lfloor j/11\rfloor$ in its band. The late repairs avoid all B0, D0 and T1 addresses. Keep the unreduced response cost of 2,047 even when the repair is only linear over the ring.

For a selected row $x$, call a raw T0 polynomial free if its eleven big slots all lie in that row on columns 32–255 and its row index modulo 128 avoids the above set. [The layout check](collisions.py) selects four blocks as follows.

| Initial row | Blocks |
|---:|---|
| 68 or 72 | 24, 25, 26, 27 |
| 69 | 24, 25, 26, 28 |
| 70 | 24, 26, 27, 28 |
| 71 | 25, 26, 27, 28 |

Every selected row has at least ten free polynomials and at most two of the eight have fewer than 19. The free polynomials of different rows are disjoint.

A failure of surjectivity gives a nonzero tuple of eight scalar functionals on the T1 rows whose pullback is a linear combination of the ordinary constraints. Count these possibilities **before** fixing the L0 observations. Fix a candidate tuple and combination. Pick an active row with at least 19 free polynomials if one exists, otherwise any active row. Expose all raw T0 polynomials except the free ones of this row. The pullback identity on each of the corresponding eleven columns determines the functional $a\mapsto f(wa)$ for that slot $w\in R_{2048}$ and a nonzero $f$. The ordinary side and all other rows are fixed on these columns. Distinct short slots have unit difference by the [short-coefficient property](../retained/argument.md#scope). Thus these functionals determine $w$ uniquely, as in [recoverShort](Slices.lean). Recomposition determines all 2,048 words of each free polynomial.

In the first case there are at most $q^{8\cdot2048+6646}$ choices and each costs at most $q^{-19\cdot2048}$. In the second, all active rows belong to the two possible smaller rows. The count drops to $q^{2\cdot2048+6646}$ and the cost is at most $q^{-10\cdot2048}$. Even after summing over the five starting rows, the exceptional probability is below $2^{-4083}$. This counting step uses full rank only to supply uniform raw values and the right inverse.

### Two types and repeated bands

Vary columns 88–175. In the two-type example subtract the variations at offset **176**. In the repeated-band example use **1056**. These are equal columns of $M$, preserving T0 and the ordinary response. Both corrected ranges avoid T1. For B0 the offset moves the within-band row by 16 or 96 respectively and preserves the slot. In the first case both rows are below 59, in the second the band is constant. For D0 the offsets move the opening row by 128 or 768. Those rows coincide because the inputs repeat with period 128 or 384 and use the [same within-row evaluation](../moving/points.hpp#L75). No opening is set to zero. The first binary read ends before column 32.

It remains to show that all ten T1 rows are independent on these variations. In columns 88 through 98 each row contains one occurrence of slot zero among the eleven digits of a T0 image. Their columns are distinct because the row residues modulo 11 are distinct and $256$ is a unit modulo 11. Keep just the ten pivot columns. The type at each entry can vary, including across band boundaries.

For the repeated bands the three raw images are $-X,X,2X$ for a uniform $X\in R_{2048}$. For two types the raw images are $X,X+Y$, where $X$ and $Y$ are independent uniform (sum of tape entries and entry 1,408). Fix $Y$ in this case. In both cases vary only the first 256 scalar words of $X$. The [base-eight digit layout](../moving/history.hpp#L120) puts their lowest digits in slot zero. For each word partition its cyclic list of $q$ values at every change of the higher digits or centered wrap of any type. For slope of absolute value $a\in\{1,2\}$ there are at most $\lceil aq/8\rceil+2a$ boundaries. Indeed the higher digits encode $\lfloor(\operatorname{center}(ax+c)+4)/8\rfloor$. Traversing the circle winds $a$ times, with at most $\lceil q/8\rceil$ interior changes and one wrap per turn. Reversing direction preserves the count. A common bound on the number of pieces is
$$
    N=2(\lceil q/8\rceil+2)+\lceil2q/8\rceil+4 .
$$

In each product of pieces, write changes in the 256 words as a single polynomial $Z$ of degree below 256. The ten pivot entries change by nonzero scalar multiples of $Z$, and all other entries are fixed. Over either big factor the determinant is a degree-ten polynomial in $Z$ with nonzero leading coefficient given by the unique pivot permutation. Distinct settings give distinct projected $Z$ because the factor has degree 1,024. At most ten settings in each product of pieces can fail. Summing over both signs and the five starts gives $5\cdot2\cdot10(N/q)^{256}<2^{-249}$. This argument permits dependence among all row types.

## From uniform rows to a fourth moment

For each of the $2s$ chosen cells the eight balanced base-16 digits of a raw word occupy $q$ distinct strings out of $2^{32}$. Move to independent uniform strings, paying density at most
$$
  (2^{32}/q)^{256s}\le \rho=q/(q-99\cdot1280).
$$
Use this bound **once** on the nonnegative quantity involving just the chosen cells. Logical bits of parity on that grid are independent. The physical bits can be dependent after packing.

Expand $C_r^4$ over the 256 outputs. Group by the subset $D$ of indices occurring an odd number of times. The empty set costs at most $3\cdot832^2/16=129792$. A particular pair has coefficient
$$
  (4w_i^3w_j+4w_iw_j^3+12w_iw_j(832-w_i^2-w_j^2))/16\le2496.
$$
A four-set has coefficient at most $24$. For a fixed source let $\beta_D$ be the absolute support expectation of the product of the corresponding parity signs. The masks in different blocks are independent, so this bias factors over blocks. Discard all factors outside the chosen $s$ blocks by bounding each by one **before** averaging over the source. No comparison conditional on the discarded values is used.

Split $D$ into two sets of coefficient indices $D_0,D_1$ according to the physical cell. In one block the sign is $(-1)^{x\cdot L(B)}$ for the concatenated logical parity vector $x$ and the common support $B$. Here $L$ is binary linear. Its two branches are the transposes of the maps taking a logical cell through [packing](../law/prefix.hpp#L32) and correlation with the indicator of $D_i$. For independent copies $B,B'$ the grid average of the squared bias equals
$$
    \Pr[L(B)=L(B')] .
$$
Indeed expanding the square leaves one for equal labels and zero for different labels by flipping a differing bit of $x$. See [orthogonalCollision and flipCharacter](Slices.lean).

### Binary ranks and collision counts

The rank of $L$ is at least the larger branch rank. The packing image is spanned by $e_k$ for $k=0,\ldots,15$ and $64,\ldots,79$, and by $e_{16a+k}+e_{128-16a+k}$ for $1\le a\le3,\ 0\le k<16$. Reflection of the support output converts correlation to convolution with a reversed indicator, with the same valuation. In $\mathbb F_2[X]/(X+1)^{128}$ put $v$ equal to the indicator's order at one, using 128 for zero. Multiplication has kernel the multiples of $(X+1)^{128-v}$. Thus the branch rank is the rank of the packing basis in the first $128-v$ coefficients after substituting $X=1+Y$. [collisions.py](collisions.py) checks all 129 ranks again by direct cyclic multiplication.

Count indicators of size $k>0$ by enumerating those containing zero and multiplying each valuation count by $128/k$. Translation preserves valuation, so counting marked members proves the formula even for periodic patterns. Combine the two cells by all size splits. Of the four-sets, 64 have lower rank 16. Charge these by one. All remaining pairs and four-sets have lower rank at least 32.

For lower rank $d$ the kernel projects injectively onto at most $128-d$ coordinates. For a fixed difference of weight $2j$ there are at most
$$
     N_j=\binom{2j}{j}\binom{128-2j}{31-j}
$$
ordered pairs of weight-31 supports, allowing even the unused colex ranks. Odd weights and weights above 62 are impossible. The [exact check](collisions.log) verifies that $N_j$ decreases. A projected difference of weight $t$ has full weight at least $t$, giving the bound
$$
 p_d=\min\left(1,2^{-196}\sum_{t=0}^{62}\binom{128-d}{t} N_{\lceil t/2\rceil}\right).
$$
The denominator uses the actual support count. With $s$ independent grid blocks the second moment of the retained product of biases is at most $p_d^s$. The grid calculation uses one mask for the two cells in each block.

### Transfer

Write $A_d$ for the counts of remaining pairs times 2,496 plus those of four-sets times 24 at lower rank $d$. By the triangle inequality in second norm the nonempty remainder after the 64 exceptions has grid norm at most $\sum_d A_d p_d^{s/2}$. Exceeding 134,000 requires a remainder above $134000-129792-64\cdot24=2672$. Apply the squared Markov bound, the single density factor and a union over 512 pairs. Restore the [earlier first-passing laws](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) only for L0 and L1. A common upper bound is
$$
   \frac{251}{250}\left(2^{-249}+512\rho
        \left(\frac{\sum_d A_d p_d^{s/2}}{2672}\right)^2\right).
$$
[The numerical record](collisions.log) rounds square roots up on a $2^{-120}$ grid and rounds the probability up at $10^{-26}$. Its estimate for $s=2$ also gives a reusable sufficient criterion below $9.29\cdot10^{-6}$ if four jointly uniform rows can be justified with the same rank budget. The low and middle character estimates, high energy and opening contribution in the [remaining test](cost.md) still have to be bounded under the earlier law.
