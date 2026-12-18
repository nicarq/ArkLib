# Eight L4 image energies on a reused setup

Use the [experiment in the overview](README.md#experiment). Let $T_9$ be the contribution to L4 input energy of all eight inner images of physical L3 row 9, counting from zero. It is determined before L3 attempts. For every fixed request,

$$
 \Pr[R_3,\ T_9\ge 1029572]<2^{-64},\qquad
 \Pr[R_3,\ T_9\ge 1097544]<2^{-170}.
$$

There is no root activity, support or rank assumption. The [previous argument for three rows](../trio/argument.md) used a specific placement and an observation that left selected T2 values uniform after fixing many other values. Here we only observe what row 9 itself requires.

## Where the randomness comes from

Use the one-draw comparison. Hold the setup-independent coins fixed, including a passing L0 response and the opening point used for the root partials. We can ignore later stopping conditions when upper bounding a nonnegative cost of this row. Let $A$ be the first 256 big setup entries of length 2,048. This is also the first 4,096 small entries of length 128. Use $R=\mathbb F_q[X]/(X^{128}+1)$.

The [layout calculation](law.py) reads the [schedule](../witness/input/fp32_dense.aks). The [earlier layout](../shifts/argument.md) and [witness construction](../reference/profiles.cpp#L164) give the following intervals.

* S1 begins with $2560\cdot6=15360$ response slots, then $1024\cdot11\cdot256/2048=1408$ opening slots. T0 begins at 16,768. The initial slots are fixed by the coins and request in this comparison.
* T1 starts in S2 at $256\cdot3\cdot16+110\cdot8\cdot512/128=15808$. Each T1 image fills 128 small slots. The seven S2 blocks 16 through 22, of length 1,024, therefore use only T1 indices 4 through 60. All the corresponding S1 rows end by $61\cdot256\le16768$. T1 multiplies those rows by $A$. The seven S2 blocks depend only on $A$ and the fixed data. No restriction is imposed on the other blocks.
* T2 starts in S3 at $1024\cdot3+30\cdot8=3312$. The 512 positions 4,608 through 5,119 of S3 row 9 use eight packed cells each from T2 indices 162 through 225. Write that index as $10b+a$ for input block $b$ and output row $a$ of the L2 matrix. Rows $a=0,1,2,3$ of length 1,024 read $A$ itself. Each of rows 4 through 9 uses a separate uniform row outside $A$. The L3 matrix is exactly $A$ reshaped as eight rows of length 512.

Write $s_b$ for those seven S2 blocks. Conditional on $A$, put
$$
 V=V(A)=\{(\langle u,s_b\rangle)_{b=16}^{22}:u\in R^{1024}\}\subseteq R^7,
 \qquad W_V=V^2\times(\pi V)^4
$$
where $\pi$ drops the final coordinate. Outputs 4 and 5 meet all seven blocks, and outputs 6 through 9 meet the first six. The six disjoint high rows map to the uniform law on $W_V$ by equal fiber sizes. Low outputs contribute a fixed offset given $A$. Thus the eight images have the form $A v(w)+o(A)$, with $w$ uniform on $W_{V(A)}$. Here $v$ inserts the [eight base-16 digit planes and packing](../law/prefix.hpp#L11) on the high positions and zeros elsewhere. The low and high positions are disjoint. The offset can depend on the entire seed. If $V=0$ every $s_b$ vanishes by testing unit coordinate vectors, so the offset and the actual row also vanish.

## Paying for the choice of subspace

First fix **one** possible nonzero $V$. For two distinct $w,w'$ in $W_V$, at least one small polynomial in $v(w)-v(w')$ is nonzero by injectivity. Its coefficients have magnitude at most 32. By [the two-factor calculation](../extension/notes.md#why-a-row-suffices), a zero in either field factor would require $a^2+b^2=0\bmod q$ in each coefficient pair. Since $2\cdot32^2<q$, this would force the polynomial to vanish. A unit in one position implies that the difference of the images under **uniform** $A$ is uniform in $R^8$. In particular the collision probability on any $j$ distinct field coordinates is $q^{-j}$.

For that projection write $d_V(A)$ for the L1 distance of the image distribution from uniform at a fixed seed, before adding the offset. Translation preserves the distance. The expected collision mass is at most $q^{-j}+1/|W_V|$, by separating equal from distinct inputs. Cauchy–Schwarz over the $q^j$ outcomes gives $\mathbb E_A d_V(A)^2\le q^j/|W_V|$. Now use the square of the largest distance at each seed bounded by the sum of squares. The [adaptiveHash lemma](HistoryMass.lean) takes normalized seed weights, unit-mass output laws, an upper bound on their averaged collision masses and a pointwise choice of one distance or zero. It gives

$$
 \left(\mathbb E_A {\bf1}_{V(A)\ne0} d_{V(A)}(A)\right)^2
 \le q^j\sum_{V\ne0}\frac1{|W_V|}.
$$

Conditioning the seed on the chosen subspace and then applying the fixed-subspace bound would be invalid. In the [field-five check](checks.py), a seed $(a,b)$ maps one uniform scalar to $ax+ab$ or $bx+ab$. Either fixed choice has mean total variation $4/25$. Using the first choice when $a=0$ and the second otherwise increases it to $36/125$.

We count possible subspaces by their short generating columns in the two CRT fields of degree 64.

1. If $\pi V=0$ and $V\ne0$, a short nonzero entry of the last block is a unit. There is a single possible image, the entire final axis. The contribution is $q^{-256}$ for two full polynomials.
2. Otherwise let $r,s$ be the two ranks. Both projections onto the first six coordinates have rank at least one by shortness, and projection loses at most one dimension per factor. Then $|W_V|\ge q^d$ with
$$
 d=64\big(2(r+s)+4(\max(1,r-1)+\max(1,s-1))\big).
$$
For each factor choose a spanning list of $r$ or $s$ columns of the seven blocks. One column can be specified by ten index bits and seven packed entries of 128 logical digits with 16 choices each, hence at most 3,594 bits. These lists determine the two field images and therefore $V$. The count $2^{3594(r+s)}$ permits redundant descriptions and different lists for the two factors.

[Exact arithmetic](law.log) checks each of 49 nonzero rank pairs contributes less than $2^{-17387}$, their sum less than $2^{-17381}$ and the complete sum less than $2^{-8191}$. Therefore the mean L1 error for a fixed projection is at most $2^{16j-4095}$. The proof uses the marginal uniform seed before any of the stopping tests involving its values.

## From projected distances to energy

For each scalar coordinate let $z$ be the sum of its first six balanced base-32 squares minus 513, so $|z|\le1023$. The top square costs at most four. The packing weights $1,2,2,2$ repeat, with total 224 per image. With $Z=\sum_i w_i z_i$ and $D=8\cdot224\cdot1023=1833216$ we get $T_9\le926464+Z$.

For even $k\le192$, expand $(Z/D)^k$ by drawing $k$ indices with replacement with probabilities $w_i/(8\cdot224)$. The product of $z_i/1023$ has absolute value at most one and uses a projection of size at most $k$. Apply the distance estimate separately to each list and average. On $V=0$ discard the zero tail. In comparing the remaining moment with uniform, the uniform **whole even moment** is nonnegative, so its factor $\Pr[V\ne0]$ may be dropped. The normalized error is at most $2^{16k-4095}$. No simultaneous maximum over projections is needed.

Extend the uniform centered field grid to all $2^{32}$ consecutive words. Its cost for the nonnegative moment is $(2^{32}/q)^{1024}<1.0001$. The six low digits are now independent uniform on $[-16,15]$ because their radix product divides $2^{32}$. The reference $Z_0$ sums 1,536 independent centered squares of weight one and 4,608 of weight two, each with mean removed equal to $85.5$. For $t>926464$,
$$
 \Pr[R_3,T_9\ge t]\le
 \frac{1.009(1.0001\,\mathbb E Z_0^k+D^k2^{16k-4095})}{(t-926464)^k}.
$$
The factor 1.009 pays for first-success selection through L2. [Integer convolution](images.py) uses the moments of $64Z_0$. The [independent cumulant calculation](checks.py) matches every order through 192. Orders 88 and 192 give the two thresholds above. [All thresholds](images.log) apply to eight images of this row. The other 88 images remain in the residual energy.
