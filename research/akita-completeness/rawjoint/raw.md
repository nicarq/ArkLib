# Raw energy before and after the sign draw

[Main results](argument.md) · [layout](layout.json) · [harmonic certificate](spectrum.json) · [probabilities](trace.json) · [fixed prefixes](realized.json)

Use the [one-group ideal experiment](../carry/argument.md) and the [56-entry family](../placement/argument.md#honest-inputs). Fix the root, signs and block assignment before sampling the shared setup. The initial ordinary point is zero. We study the scheduled responses and next inputs on the direct path. Prefix mass here refers to the experiment with fresh ideal endpoints, coefficient admission and successful first choices where required. We do not infer lower bounds on any external prover's ability to pass unrelated checks. The initial estimates use the uniform setup tape and one potential draw at each early level. We account for the actual independent scalar law and failed early draws below.

At fixed S3, form a column for each possible signed shift of each of its twelve rows, using all 512 positions at once and square-root weights from the repeating list $1,2,2,2$. Let $G$ be their Gram matrix. For one support per row let $D_0$ be the trace of the principal matrix on those 372 columns. The weighted raw response energy $W$ is the quadratic form on their independent signs, so $\mathbb E_{\rm signs} W=D_0$ for each fixed support tuple before checking the nonce. We bound the **minimum** trace over these tuples. The trace bound applies even if a support is chosen after observing all the trials. It is not a lower bound on an individual realized quadratic form.

## The four weighted residue groups

Trace packing sends logical coordinate $k$ to one singleton or two signed positions, all congruent to $\lfloor k/4\rfloor\bmod 4$. Both outputs of each Hadamard pair have the same residue. Shifts preserve equality of those two weights. Their cross terms therefore cancel even after applying response weights. A logical square has initial multiplicity $b_k=1$ if $4\mid k$ and 2 otherwise. In each of the four residue groups $\sum b_k=56$, $\sum b_k^2=104$. A shift puts one group at weight one and the rest at two.

In a segment of $n$ polynomials from a single S3 row let $Y_l$ be the sum, in residue group $l$, of $b_k(x_k^2-21.5)$ over the segment. Every shift contributes at least
$$
 392\cdot21.5 n-\sqrt{13}\,\|Y\|_2.
$$
The squared Euclidean length of any permutation of $(1,2,2,2)$ is 13. Sum this inequality over 31 shifts. Omitted segments contribute nonnegative energy. We sum the $L^2$ norms of the deficit terms by the triangle inequality. It needs no independence between segments, or between their tests.

## The low and middle digits of Z2 on all 1,024 positions

The [T1 placement](../joint/rows.md#an-honest-input-family-with-seven-blocks-at-once) gives distinct independent raw uniform polynomials on T1 rows 4 through 59 in the uniform setup marginal, because their only inputs are short units at distinct setup slots $2r$. S2 blocks 16 through 21 supply six such digit vectors at each position. Block 22 gives a seventh before position 960. Each scalar has eight digits and each position uses at most 128 scalar words per block. For a pair of positions, injectivity compares their **nonnegative** test functions to independent balanced digits at cost
$$
 \delta=(2^{32}/q)^{2\cdot7\cdot128}<1.0001,\qquad q=2^{32}-99.
$$
This comparison can include unused digits of a word. Distinct digit positions are distinct in the comparison, even if they came from the same word. The other S2 blocks can depend arbitrarily on these words. In particular, the ordinary quotients overlapping positions 192 through 431 need no fresh setup hypothesis.

Let $z$ and $z'$ denote L2 response scalars at **different** positions and any coefficient indices. Extend the low and middle digits periodically even on an overflow. For frequencies $f,g\bmod256$, first fix all S2 entries. Average the fresh signs of the L2 challenges at fixed supports. Each selected shift contributes
$$
 \cos(2\pi(f y+g y')/256)
$$
where $y,y'$ are the two signed physical entries including wrap. Take absolute values and discard every factor except those of the $d$ common input blocks just identified. Only now compare those digit vectors to the independent law. This order avoids treating a setup-dependent offset as constant when its own inputs change.

In one retained block, draw an edge from the packing group supplying $y$ to the one supplying $y'$ for each of the 31 distinct shifts. Vertices are independent across groups and across positions. The bipartite multigraph has maximum degree two, since a group supplies at most two physical entries, each used at most once. Its paths and even cycles split into two matchings, including double edges. Cauchy–Schwarz between the matchings bounds the expectation of the absolute product by the product of the square roots of the individual cosine second moments. For a single position take $g=0$ and distinct dummy vertices.

For $m=1,2$ logical inputs in one physical entry put
$$
 a_f=\left|\frac{\sin(\pi f/8)}{16\sin(\pi f/128)}\right|,\qquad
 v_m(f)=\sqrt{(1+a_f^{2m})/2},
$$
with $a_f=1$ at multiples of 128. These are from the doubled-frequency character of a uniform digit. The square-root second moment is at most $\sqrt{v_m(f)v_{m'}(g)}$ by $(1+ab)^2\le(1+a^2)(1+b^2)$. A second Cauchy–Schwarz averages over a common support. Decompose the first $2^{98}$ colex supports into [cylinders](../selection/law.py) of $k$ free sites among $n$ and $31-k$ fixed sites. At most 32 sites in the free range are singletons. By the elementary symmetric mean inequality, the mean product of the $v$ factors for one frequency is at most
$$
 B_f=\sum_{\rm cylinders}\frac{\binom nk}{2^{98}}v_1(f)^{31-k}
 \left(v_2(f)+\frac{\min(n,32)}n(v_1(f)-v_2(f))\right)^k.
$$
An empty product equals one. Hence the full absolute joint character is bounded by $\delta B_f^{d/2}B_g^{d/2}$. Use $d=7$ only when both positions precede 960. No output-coordinate independence has been assumed.

For either plane write $F=x^2-21.5$. Its Fourier constant vanishes. For the low plane its nonzero magnitudes are $1/(2\sin^2(\pi k/16))$ at frequencies $16k$, $1\le k<16$, by second differences. For the middle plane, repeat each low value 16 times with the shift from the first carry. At $k$ nonzero modulo 16 multiply the same amplitude indexed by $k\bmod16$ by $|\sin(\pi k/16)/(16\sin(\pi k/256))|$. Other nonconstant coefficients vanish. The shift affects only phases.

The [outward calculation](spectrum.py) sums these magnitudes against $B_f^{d/2}$. For $d=7,6$ respectively take $e_d=.501,.501$ on the low plane and $2.47,3.47$ on the middle. Thus $|\mathbb E F F'|\le1.0001 e_d^2$ for different positions. For a repeated position use Cauchy–Schwarz and $\mathbb E F^2\le421$ on the low plane or 479 on the middle. For this last check the uniform second moment is $1513/4$. This bounds each Fourier magnitude before repetition, with the exact parity coefficient used for the low plane.

Segment each plane at the six S3 row boundaries, since position $j$ with digit $p$ goes to $3j+p$. If $k$ among its $n$ positions precede 960, a valid $L^2$ price for the segment deficit is
$$
 31\cdot56\sqrt{52\left[nv+1.0001\left(k(k-1)e_7^2+
 (n(n-1)-k(k-1))e_6^2\right)\right]},
$$
where $v=421$ or 479. This also accounts for every pair of distinct coefficient indices at a repeated position. The third digit, E2 and compression are left out of the lower bound.

## T2 segments on the same tape

Each assertion here concerns a separate marginal. We use no independence between different A2 products unless covered by the same ten-output argument. Index one A2 output by row $a=0,\ldots,9$. A source at column $j$ reads small slot $1024a+j$, inside big slot $64a+\lfloor j/16\rfloor$. All nonzero short physical polynomials are units by the [short-unit proof](../extension/notes.md#why-a-row-suffices). Thus at a nonzero source position an unused small slot supplies a uniform product. All indicated A2 outputs for a fixed source block have disjoint pivot slots. The [layout check](layout_check.py) gives the addresses. Extend any out-of-range Z1 entry by taking its three balanced digits periodically, independently of the other entries. At the selected early columns only one short unit contributes. At the later selected columns of the six-block example at most seven rows contribute, giving magnitude at most $7\cdot31\cdot4=868$. The pivots used below consequently have unambiguous full encodings even on extensions of the other positions.

For **every** fixed assignment take these 154 T2 polynomials.

* Blocks 0 through 5 supply 60. S1 has one unit at each column $2r$ of the early active rows. Pick the complete Z1 positions 12, 32, 54, 76, 96, 118 respectively. At these positions the product of two units is nonzero and small. The relevant 48 small slots contain a nonzero packed entry. All columns used by these blocks precede the suffix at 128. T0 observations only need the big setup slots $I=\{43r\}$. All three big slots of the chosen position in each A2 output avoid $I$.
* Blocks 12 and 13 supply 20. These are E1 from rows 0 through 63. The [early partial formula](../row4/rank.md#the-additional-opening-observation) gives nonzero inputs away from endpoint degeneracies, and the inputs are fixed by the early coins.
* Block 15 supplies the first four outputs. Its E1 and early T1 inputs are determined by S1 and the slot 8 of T1 row 4. The first half of that uniform row supplies columns 960 through 1023 and vanishes with probability $q^{-1024}$. For $a<4$ the corresponding big slots 60 through 63 plus $64a$ avoid $I$, the F0 prefix below 32, slot 8 and all B0 reads, which start at 264.
* Blocks 16 through 22 supply 70 by the [linear-observation argument](../carry/next.md#a-packed-row-built-from-linear-observations), since all contain complete nonzero early T1 inputs. The rank exception per block is below $2^{-19450}$.

For the **six-block placement**, cycle $r=4,\ldots,59$ through $327,492,703,891,1010,359$ in that order. Either sign is allowed on each entry. All assignments use eligible positions and pass [test A](../seven/setup.md#test-a-delete-the-used-slots) since the B0 intervals start at 660 or later. The six active T0 polynomials are jointly uniform independent of the first 640 big slots. Each uses a different disjoint set of slots, with at least one unit at index $43r\ge640$. For this placement use **276** T2 polynomials.

* Include the previous 154, extending block 15 to all ten outputs because B0 avoids the entire A2 tape.
* Blocks 6 through 11 supply 60. Use Z1 positions 141, 166, 182, 203, 230, 246. Each contains a T0 segment from a later row. Its selected big slot includes a complete base-eight plane on 256 uniform scalars. A zero plane has mass at most $(2^{33}/q)^{256}8^{-256}<2^{-511}$. Conditional on S1 and all other masks, vanishing of that response fixes the one L1 signed challenge multiplying a nonzero short entry, of mass $2^{-129}$. This covers any simultaneous suffix contribution. Use the three big slots at each selected position, disjoint from $I$, the F0 prefix and B0.
* Block 14 supplies ten. The S1 row 80 is nonzero except for a zero T0 polynomial. Its evaluation is nonzero at a Boolean vertex of the twelve axes, hence a nonzero multilinear polynomial in at least one coordinate. Its vanishing has mass at most $12/q^4$. Columns 512 through 543 have free pivots.
* Blocks 25 through 28 supply 40. Fix T0, which leaves A2 and A1 uniform. The T1 inputs are fixed, with a complete active row 79, 86, 95, 103 respectively. Apply the same [linear-observation argument](../carry/next.md#extension-using-a-local-rank-test-on-the-root).
* Block 29 supplies outputs 4 through 9. The second half of T1 row 108 occupies columns 0 through 63. T0 fixes the nonzero input of that row and is independent of the A1 prefix. For each output discard any of its four big slots in $I$. At least three native groups remain. An all-zero group has probability $q^{-256}$. These pivots are above the early A1 and compression reads and below B0. Conditioning on earlier data using all other slots fixes even the quotient input to this block.

The sum of the listed exceptional masses, including $24/q^4$ for the early endpoints and the zero T0 possibilities, is below $2^{-110}$. Each retained segment of $n$ digit polynomials stays inside a single S3 row and one source block. Eight-digit injection at cost below $1.0001$ bounds its nonnegative squared deviation by its independent reference value times this factor, with the local rank indicator included. In particular the $L^2$ price is
$$
 31\sqrt{52\cdot1.0001\cdot104n\cdot1513/4}.
$$
Where a pivot test fails, use the deficit multiplied by its own good indicator in the sum of norms and charge failure separately. This avoids conditioning a later marginal on an unrelated successful rank test.

## Probabilities and first success

The [sum](trace.py) gives reference centers $856959040,1111956608$ and deficit norms at most $67152936,72103818$. For each pair $(c,r)$ and threshold $t<c$, the uniform single-path probability of losing the lower trace test is bounded by $r^2/(c-t)^2$ plus rank exceptions. Intersect with passage of the first three coefficient tests on their **first** draws. L0 cannot overflow here, since its support positions are disjoint. L1 and L2 cost less than .00472 by the [uniform overflow bounds](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). At most $2^{23}q/2^{64}$ more is lost by total variation for the whole setup. Together the subtractions beyond the squared ratio cost less than .006674. On these successful first paths the true retry rule agrees with the one-draw construction. We make no claim after conditioning on a particular setup or transcript.

For a fixed support write $Y=W-D_0=\epsilon^\top B\epsilon$ with zero diagonal. Its variance is $\sigma^2=2\|B\|_F^2$. A fourth-power expansion, taking absolute coefficients and replacing each even sign moment with the corresponding larger or equal Gaussian moment, bounds $\mathbb EY^4$ by the fourth moment of a Gaussian quadratic form with entrywise absolute matrix $A=|B|$. The latter has zero trace and the same squared Frobenius norm. Diagonalization and the centered chi-square fourth moment give $3\sigma^4+48\operatorname{tr}(A^4)\le15\sigma^4$.

For $\sigma>0$, use $x=Y/(\sqrt{10}\sigma)$. The polynomial $P(x)=x(2-x)(1+x)^2=-x^4+3x^2+2x$ is nonpositive for negative $x$. Everywhere it is at most $97/20$ by the identity
$$
 97/20-P(x)=(x^2-28/15)^2+(11/15)(x-15/11)^2+19/9900.
$$
Thus $\Pr[Y\ge0]\ge(3/10-15/100)20/97=3/97$, also true for $\sigma=0$. This elementary certificate nearly attains the [Veraar fourth-moment estimate](https://arxiv.org/abs/0803.0727) for second-order sign sums. [Finite inequalities in Lean](Raw.lean).

For the six-block placement, the joint mass of reaching the first L3 proposal with $W>996000000$ exceeds $.606\cdot3/97$. If this proposal passes it is the selected one. By the [earlier reverse estimate](../high/rounding.md#5-reverse-implication) its joint mass with passage and $H\le850000$ costs less than $2^{-182}$. Thus with probability above **1.87%** either the first L3 proposal fails its encoding or it passes with $H>850000$. The split between those two events is unknown. This gives no positive lower bound on failed completeness or on high energy after selection alone.

## Exact moments at a fixed source

For a column index $i=(r,k)$ let $p_i$ be its inclusion probability and $p_{ij}$ the joint inclusion probability. Count the same-row pair from each colex cylinder by fixing its required free sites and choosing the rest. For different rows multiply marginals. Before selection,
$$
 \mathbb EW=\sum_i p_iG_{ii},\qquad
 \operatorname{Var}(W)=
 \sum_{i,j}(p_{ij}-p_ip_j)G_{ii}G_{jj}+4\sum_{i<j}p_{ij}G_{ij}^2.
$$
The second term uses orthogonality of distinct sign pairs. The [implementation](realized.py) groups repeated input columns, uses all four rotations of the weights and retains wrap signs. It independently sums exact single-output laws for the means of both planes, checking the raw mean against the Gram computation. On all three reconstructed inputs the envelope is below 496, so these are also first-success moments. With general one-draw pass probability $p>0$, the selected law on passing proposals is the original law there multiplied by $(1-(1-p)^{4096})/p$ before normalization. Every application beyond those three sources must retain the pass indicator or use an upper bound.
## What survives a nontrivial rejection rate

Fix any earlier history with one-draw rejection probability $r<1$. For a raw tail $B=\{W>t\}$ take any one-draw enclosure $l\le\Pr(B)\le u$. At that history the joint mass of selection and $B$ lies between
$$
 (l-r)_+\sum_{j=0}^{4095}r^j,\qquad
 \min(u,1-r)\sum_{j=0}^{4095}r^j .
$$
Indeed only the final proposal must pass. If only $r\le r_0<1$ is available, the lower bound remains valid at $r_0$ since $(l-r)_+/(1-r)$ and $1-r^{4096}$ are nonincreasing. For an upper bound use $\min(1,u/(1-r_0))$. A computable $r_0$ comes from summing the [exact one-coordinate laws](../selection/selection.md) outside the legal interval, or a [histogram bound](../joint/admission.md). Marginal tails suffice for that union, while their product need not give the correct pass rate.

For example on histories with $D_0>996000000$ for every support, the one-draw lower bound is $3/97$. When $r\le.02$ the selected joint lower bound exceeds 1.11% at each such history. The earlier high-plane reverse bound can be subtracted only after averaging over those histories. Their mass with this extra rejection condition is unknown. For any fixed history, writing $\mu,v$ for the one-draw mean and variance above, the selected conditional mean differs from $\mu$ by at most $\sqrt{vr/(1-r)}$ by Cauchy–Schwarz against the centered pass indicator. The zero-rejection examples use the [stronger direct count](selected.md).
