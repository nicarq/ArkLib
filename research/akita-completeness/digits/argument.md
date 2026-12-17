# A product test for two response planes

## Experiment and statistic

Use the [direct opening experiment](../exterior/argument.md#experiment) and the [integer response](../mixed/argument.md#model). Fix a full-field root and ordinary opening point independently of the coins and setup. Write $J$ for reaching L3. In the first calculation the setup is uniform over $\mathbb F_q$ at each distinct word address, $q=2^{32}-99$, and we pre-sample a single independent proposal at L0, L1 and L2. Repeated addresses always give the same word.

For $0\le j<1024$ and $0\le i<128$ let $z_{ji}$ be coefficient $i$ of
$$
 Z_j=\sum_{b<30}s_{bj}m_b \pmod{X^{128}+1}.
$$
All signs of a mask are reused across all positions. The new masks $m_b$ are independent of each other and of the earlier inputs. The integer lift has magnitude at most $30\cdot31\cdot16=14880$. On the lifted integer put
$$
 x=(z+8)\bmod16-8,\qquad y=((z-x)/16+8)\bmod16-8.
$$
The pair is determined by $z\bmod256$. It agrees with the real digitization whenever a proposal passes. It also gives a total function for bounding nonnegative moments off that event. For example the step from 7 to 8 changes $(7,0)$ to $(-8,1)$.

For $w_i=1$ at multiples of four and 2 elsewhere, set
$$
 A_j=\frac1{224}\sum_i w_i H(x_{ji},y_{ji}),\qquad
 \overline A=\frac1{1024}\sum_j A_j.
$$
Use $H=x^2,y^2,x^2+y^2,x^2 y^2$ for $L,M,L+M,O$. The last observable multiplies the squares **before averaging**. The weights for the individual energies follow from [pack](../law/prefix.hpp#L32). Overlap is a logical coefficient statistic with the same weights.

## Where the randomness comes from

Freeze the L0 proposal and all setup-independent early choices. We only need L0 draws passing their coefficient check. S1 rows 0 through 59 are then fixed. Their T1 images are linear in the same vector of uniform setup ring elements. The [two-component calculation](../carry/argument.md#local-linear-observations) gives two residue fields of degree 1024 in $R_{2048}$. A nonzero short row has a unit entry. Any set of rows of full row rank in both fields gives independent uniform images by surjectivity of the linear map, without revealing any other setup words. Within one image all 2048 native field coordinates are uniform and independent.

In S2 the 128 cells of image $r$ begin at $15808+128r$. Each group of 16 consecutive cells at an aligned boundary covers eight digits of 256 complete field words. In particular, for $16\le b\le21$ and $j<1024$,
$$
 r(b,j)=\left\lfloor(1024b+j-15808)/128\right\rfloor.
$$
The first mask block runs from the second half of row 4 through the first half of row 12. Subsequent blocks advance by eight rows. Distinct aligned subgroups of a shared boundary row use disjoint native coordinates. Set $B_1=\{16,17,18\}$ and $B_2=\{19,20,21\}$.

| Name in the certificates | Position groups | Sufficient test, separately in each CRT component |
|---|---|---|
| joint | One group of 1,024 | Independent rows 4 through 28 and, separately, 28 through 52 |
| parity | Two groups of 512 | Within each of those two ranges, independent even rows and separately independent odd rows |
| window | One group of 1,024 | For each of the six blocks, its nine image rows have rank nine |
| rows | Seven groups of 128 and two of 64 | In each [class modulo eight](../mixed/argument.md#which-positions-are-covered), at least $d=2$ or $6$ nonzero rows among rows 0 through 59 |

For parity, the parity of $r(b,j)$ depends only on $j$. For rows, split the one straddling class at the mask boundary and use the first $d$ qualifying rows of each class. The S2 cells of these $d$ rows within the group use $d$ distinct masks. For joint and parity only the images **inside each triple** need to be jointly uniform. For window and rows only the marginal for each chosen mask needs to be uniform. These tests use S1, before seeing setup or the L2 masks. They do not condition on realized T1 values.

Earlier acceptance may depend on setup. In estimating the expectation of a nonnegative product, drop those restrictions after extending the chosen T1 cells using the same setup. All other S2 inputs may be arbitrary functions of the preceding coins and setup, fixed before the L2 masks. We drop the restrictions on the whole product before Fourier expansion. Dropping them separately on complex modes could invalidate the estimate.

## Root-only guarantees

* For the joint test, choose one block of the root, put a unit digit at $k=43r$ for $4\le r\le52$, and leave all other digits zero. In field representation these entries can use $128^{k\bmod5}$ in the indicated ring coefficient. The L0 mask coefficients already fit the first base-8 digit. Position $6k=256r+2r$ yields distinct pivot columns. A rank-deficient example for window takes $k=43(r\bmod12)+512\lfloor r/12\rfloor$ for $r<60$. The pivot repeats every 12 rows. Every nine consecutive rows have full rank.
* For parity, fix one base-128 source plane $e\in\{0,\ldots,4\}$. Suppose the only possibly active digit columns have $k\equiv e\bmod5$. For **each** $r=4,\ldots,52$ choose such a column with $j=6k-256r$ in $[0,250]$ and at least one coefficient among the 1,024 input blocks not divisible by eight. There are at least eight candidate slots per row before the activity test. Values, signs and active blocks may vary across the root. They can include the dense repeated unit and sign patterns.
* At that column the lowest valuation $c$ is at most two. If both first base-8 response digits are identically zero, every coefficient vanishes modulo 64. The [four-bit injection](../mixed/argument.md#reading-a-mask-from-low-bits) after division by $2^c$ implies at most one choice of the selected L0 mask given the others. Thus the chance of a missing pivot in any designated row is bounded by $49\cdot2^{-128}$ before first-passing transfer. This permits shared masks across the 49 tests.
* In a parity list, earlier rows are $r-2h$ for $1\le h\le12$. At either proposed pivot $j+\delta$, $\delta=0,1$, their absolute column offset modulo 30 relative to $6e$ is $\delta-2h\bmod30$, in $[6,29]$. All potentially occupied offsets are between 0 and 5. Thus both proposed pivots vanish on every earlier row. At least one is a unit on row $r$ outside the exceptional event. [triangularRows](Digits.lean) gives linear independence over each field. This argument has no periodicity assumption on the values.
* For rows, the [root activity criterion](../mixed/argument.md#which-positions-are-covered) needs $d$ credited rows per class. It costs at most $8d\cdot2^{-128}$. For an arbitrary root the same bounds hold for the supported portion by zeroing uncovered groups in each observable and retaining denominator 1024. Selection of groups occurs before setup. The factor of an omitted position can be taken as $1-s\le1$. For a rank test without a root-only guarantee, include its success in the event instead of assuming it succeeds.

## Product and modes

For $0<s<1$, a range $[0,B]$ and a center $c>0$, use
$$
 P=\prod_j(1-s+s A_j/c).
$$
If $\overline A\ge t$, concavity of the logarithm and monotonicity give
$$
 P\ge D=(1-s)^{1024-h}(1-s+s B/c)^h,\qquad h=\lfloor1024 t/B\rfloor .
$$
[productTail](Digits.lean) proves the step with $x_j=A_j/B$. It is pointwise. One factor contributes at most one frequency at one coefficient of its position, so no repeated use of a position occurs in this expansion.

For the normalized discrete Fourier expansion of the scalar function on $\mathbb Z/256$, take $c=\widehat H(0)+|\widehat H(128)|$ and $a_f=2|\widehat H(f)|$ for $1\le f\le127$. The centers for middle, sum and overlap are $21.5,43.5,473$ respectively. The range limits are 64, 128 and 4096. Zero and parity together cost at most $1-s+sc/c=1$ in each factor. The other frequencies cost $s a_f/c$ each, with coefficient index averaged with weights $w_i/224$. The sign of a frequency is immaterial in the magnitude bounds below. Middle has zero coefficients at every nonzero multiple of 16, since summing over all 16 possible middle digits gives the same result for every low digit.

In the weaker geometry one can first majorize $y^2$ pointwise by
$$
 25.240+\frac1{1000}\sum_{k=1}^7 b_k\cos((2z+1)k\pi/256),
 \quad b=(-28821,6343,-3042,1448,-930,478,-253).
$$
This is the major test. The sumMajor test adds $x^2$ to this expression. The shift by half a step retains the asymmetric carry. [spectrum.py](spectrum.py) certifies all 256 inequalities. Use the original $B$ in the lower bound on $P$, then replace each factor by its nonnegative upper bound when estimating the expectation. No symmetry assumption on an individual response or a pair of responses is needed.

## Decoupling only the mask draws

Fix a character in this expansion. With setup and earlier coins fixed its expectation over the L2 masks factors across blocks. Let $\phi_b$ be the corresponding conditional expectation for block $b$. The other factors have modulus at most one. The same scalar character indices are used for each block.

For joint and parity, set $a=\prod_{b\in B_1}|\phi_b|$ and $b'=\prod_{b\in B_2}|\phi_b|$. Apply $ab'\le(a^2+(b')^2)/2$ before averaging setup. [pairedGroups](Digits.lean) proves the finite expectation inequality. For window and rows use $\prod_{b}|\phi_b|\le d^{-1}\sum_b|\phi_b|^d$ on the $d$ selected masks. In particular repeated T1 images are allowed.

Now replace the selected T1 digits in each **nonnegative** term by independent logical digits uniform on $[-8,7]$. By injectivity of the eight-digit representation the price per native word is at most $2^{32}/q$. For a group of $n$ positions we use
$$
 \rho=\frac q{q-99m},\qquad m=16n\cdot
 \begin{cases}6&\text{joint or parity},\\1&\text{otherwise}.\end{cases}
$$
This follows from $(1-99/2^{32})^m\ge1-99m/2^{32}$ with slack. Using six instead of three is conservative. The comparison does not replace the original shared setup in the protocol.

In the independent digit calculation each square expands with two independent copies of the actual mask sampler. For a triple this gives three independent differences $D_\ell=m_\ell-m'_\ell$. For a single $d$th power it gives one sum $D=m_1-m_2+\cdots-m_d$ with alternating signs. Write $N=\sum_\ell\|D_\ell\|_2^2$ for either case. The same differences occur at every position in the group.

## A common bound for both planes

Let $\psi$ be the physical packing map and $D^*$ the signed reversal representing the transpose of negacyclic multiplication. A selected frequency $f$ at coefficient $i$ and one position has digit factor in absolute value
$$
 \prod_{\ell,k} u\big(f(\psi^\top X^iD_\ell^*)_k\big),
 \qquad u(a)=\left|\frac1{16}\sum_{h=0}^{15}e^{2\pi i ah/256}\right|.
$$
Shifting each uniform digit by $-8$ changes only the phase. This formula uses independence of the logical inputs at distinct positions in the comparison law. All cells come from whole aligned digitizations.

For $16\nmid f$ choose $r_f\le1$ with $u(fj)\le r_f^{j^2}$ for $1\le j\le4$ in the triple case and $1\le j\le 2d$ in the single case. These ranges cover the largest possible absolute entry after the signed pair transform. Since $\psi\psi^\top$ is diagonal with entries 1 at indices 0 through 15 and 64 through 79, and 2 elsewhere,
$$
 W_i=\sum_\ell\|\psi^\top X^iD_\ell^*\|_2^2,\qquad
 N\le W_i\le2N,\qquad \sum_i w_i W_i/224=7N/4.
$$
The mean identity holds for each translated input coordinate. The singleton positions have eight representatives per residue modulo four. The exponential chord gives
$$
 \sum_i (w_i/224)r_f^{W_i}\le(r_f^N+3r_f^{2N})/4.
$$
At $N=0$ use one. This calculation keeps the common $N$ inside the final expectation. Replacing each position by its separately averaged bound would lose dependence.

If $f=16k$ is neither zero nor parity, orthogonality forces every $\psi^\top X^iD_\ell^*$ to vanish modulo $16/\gcd(k,16)$, a multiple of four. Multiplying by $\psi$ forces all $D_\ell$ even. For one difference the supports must match, with probability $2^{-98}$. Three independent differences require all three matches. In the single sum, after fixing the first $d-1$ masks there is at most one admissible last support giving even parity. Thus one such frequency anywhere costs at most $2^{-98p}$, with $p=3$ for triples and 1 otherwise.

Let $T=\sum_f a_f$ and $F(N)=\sum_{16\nmid f}a_f(r_f^N+3r_f^{2N})/4$ over the folded frequency list $1,\ldots,127$. For the product $P_g$ on a group of $n$ positions,
$$
 \mathbb E P_g\le U_g=
 \rho\left[\mathbb E_N (1+s F(N)/c)^n
 +\mathbf1_{\exists f:\ 16\mid f,\ a_f>0}\,2^{-98p}(1+s T/c)^n\right].
$$
To see this, use the triangle inequality on the finite character expansion. Terms with a low-only nonparity frequency use the exceptional estimate and are overcounted by the entire sum norm. For the remaining terms, drop parity factors of magnitude at most one. At fixed differences, each new position now contributes at most $1+s F(N)/c$. The same auxiliary mask law applies to every character, allowing summation inside its expectation. The indicators and $T$ exclude the zero and parity modes. In particular there is no exceptional term for the middle-only test.

## Actual sampler and finite bounds

[The sampler](../refs/stream.rs#L10) selects one of the first $2^{98}$ colex supports of weight 31 in 128 and 31 independent signs. [masks.py](masks.py) computes the following laws.

1. For a pair, count support pairs bit by bit from the top of the largest allowed colex bitmask. The state retains the remaining weights, two equality flags against the ceiling and the overlap $h$. [verify.py](verify.py) also counts the full law independently. For two colex cylinders order the free prefixes by $n\le m$. The first support contains a fixed number of elements inside the second free prefix. The overlap there is hypergeometric, and the overlap of the two forced sets adds a constant. These counts agree at every $h$. Conditional on that overlap, $N=2(31-h)+4R$ with $R$ binomial of parameters $h,1/2$. For triples convolve this exact law three times.
2. For a sum of six signed masks, use $0<z<1$ and $u_r(z)=2^{-r}\sum_i\binom ri z^{(2i-r)^2}$. Given the supports, the transform $\mathbb E z^N$ equals the product of $u_{r_i}(z)$ over the occupancy counts $r_i$. Adding a support multiplies this by the product over its indices of $q_r=u_{r+1}/u_r$. After $j$ masks let $p_*=\max_{r\le j}q_r$ and $\sigma=\max(0,\max_{1\le r\le j}(q_r-z)/r)$. Each [colex cylinder](../selection/law.py) fixes $31-k$ indices and chooses $k$ uniformly among $n$ others. Bound the forced factors by $p_*$. Maclaurin's inequality for elementary symmetric means bounds the expected product over the optional indices by $\min(p_*,z+31j\sigma/n)^k$ since $\sum r_i=31j$. Average over the cylinder masses $\binom nk/2^{98}$ and iterate these conditional upper bounds. Intermediate factors are allowed to exceed one.
3. For even $h$ use $\Pr[N\le h]\le z^{-h}\mathbb E z^N$ at every grid point. The sum of 186 signs has even squared norm. At zero also use $2^{-129}$ since at most one final signed mask could cancel all preceding ones. Clip the upper CDF to one at 186 and put its increments at the corresponding even values. This upper CDF dominates the true one, so it bounds the expectation of the decreasing test from above by summation by parts. For two masks use the exact pair law.

[spectrum.py](spectrum.py) computes intervals for $\cos(k\pi/256)$ from seven half-angle steps starting at $\cos(\pi/2)=0$ and the two-term cosine recurrence. It uses a $2^{-640}$ grid, outward integer square roots and endpoint products, followed by upper bounds on the modulus of the complex sum. The nonnegative scalar observations allow direct interval summation. Binary search on a $10^{-7}$ grid certifies each $r_f$ by integer powers. [bounds.py](bounds.py) rounds nonnegative powers upward on a $2^{-128}$ grid. The transform calculation rounds upward with $2^{-640}$ precision. The fixed [test choices](tests.tsv) give separate valid upper bounds for each threshold without fitting to any observed witness.

## Combining dependent groups and stopping

With $k$ groups, a product threshold $D$ gives a single-proposal bound
$$
 \Pr[J\land\overline A\ge t\land\text{geometry holds}]
 \le \left(\frac{\prod_g U_g}{D}\right)^{1/k}.
$$
Indeed, on the event the product of the $P_g/U_g$ is at least $D/\prod_g U_g$. Their arithmetic mean is at least its $k$th root, and has expectation at most one. This is the [meanPrice](Digits.lean) argument after rescaling. It permits arbitrary dependence across groups. Here $k=1,2,9$. The rows bound uses $U_{128}^7 U_{64}^2$ in the numerator.

The product_bits column rounds this bound up to a power of two. For $k=1$ the subsequent calculation can retain finer dyadic precision. Add the root activation allowance, when applicable, before [the ideal transfer](../exterior/argument.md#how-often-does-the-score-exceed-the-residual). The table budgets $49\cdot2^{-128}$ for the first three tests and $8d\cdot2^{-128}$ for rows. This covers the explicit root tests. No estimate here charges arbitrary rank failure to this allowance. For an upper probability $v$ in the uniform setup, one-proposal model, the ideal bound is $1.009(64v^9)^{1/10}$. This uses at most $2^{23}$ setup word addresses, total variation at most $q/2^{64}$ at each independent word and first coefficient success at L0 through L2. The table computes ideal_bits using exact tenth powers. It concerns the probability of the joint event, with no division by the chance of reaching L3.

For the low plane the [earlier comparison](../mixed/argument.md#moment-calculation) gives $2^{-31}$ at 25. Its proof works uniformly for any chosen subset of the nine groups if the denominator remains 1024. Indeed the moment norm sum only decreases when groups are omitted, and the centering allowance of 22 per position is unchanged. Use adaptive coverage for this low test when applying a rank hypothesis. The designated rows in any successful rank test supply at least two active rows in each class. For full root tests one may charge missing activations just once across the union. For example the parity result uses
$$
 2^{-31}+2^{-25}+2^{-21}<2^{-20}
$$
for $L>25$, $M\ge35$ or $O\ge1024$. A possible failed activation is included in the middle estimate, even when first used to exclude a bad low-plane event. Formally bound the union of a missing pivot and a middle violation on valid pivots together, then bound the remaining two events restricted to valid pivots. The two-row overlap estimate also bounds overlap on the subset covered by six rows. [verify.py](verify.py) checks these sums. The direct sum test in the table is a separate estimate for $L+M$.

## Verification scope

[Digits.lean](Digits.lean) proves the balanced carry identity, the signed pair norm, the logarithmic and exponential chords, the two-triple inequality, the product threshold, the finite event and group pricing steps and triangular independence. [AuditDigits.lean](AuditDigits.lean) prints their axiom lists. The ring instantiation, Fourier reduction, probability model, sampler transform, numerical intervals and application to the concrete history remain mathematical arguments with executable checks. There is no end-to-end Lean theorem for the table.

[record.hpp](record.hpp) checks the 30-entry repetition of S1 in three examples and records the first cycle. Shifting a row advances 256 entries, which is 16 modulo 30. Split each 30-vector into even and odd subsequences of length 15. In each CRT field the simultaneous shift acts by 8 modulo 15 on both subsequences. It has 15 distinct eigenvalues since $\gcd(8,15)=1$. The orbit spans dimension 15 if at every fifteenth root of unity at least one subsequence has nonzero evaluation. The Vandermonde matrix of the orbit is then invertible on those 15 modes. [observed.py](observed.py) tests this using the subfield generated by $Y=X^{256}$ with $Y^4=\pm i$. The minimal polynomial has degree four because $X$ has degree 1024 and degree at most 256 over that subfield. Testing all 256 coefficient slots in this basis is exact. The reported hashes pin the 30 input entries. This full-rank check is specific to the saved draws.

[replay.sh](replay.sh) rebuilds the [corrected histories](../reference/profiles.cpp) in a temporary directory. Each witness must match its stored hash. We invert the packing, check each digit, reconstruct the response and check the energy identity. The covariance column is $O-LM$ on the weighted sites of a single history. The separate [raw readout check](../mixed/readout.hpp) verified these same hashes against response convolution. The replay does not infer an event probability from a sample frequency.

## Literature search

[Graphify record](graph.json) pins eight graph searches and a catalog search, the graph snapshot, source hashes, claims and pages. Three leads influenced the argument.

* [Mechanized Proofs of ORAM Correctness, Security, and Failure Bounds, p. 3](https://eprint.iacr.org/2026/2321.pdf#page=3) uses occupancy models, negative association and generating functions. This suggested counting support occupations before averaging over signs. The transform above derives the conditional product bound for the truncated sampler directly.
* [A Critique on Average-Case Noise Analysis in RLWE-Based Homomorphic Encryption, p. 4](https://eprint.iacr.org/2025/1036.pdf#page=4) distinguishes dependency patterns in polynomial multiplication. We separate the two triples before the digit comparison and also allow completely repeated marginal images.
* [Succinct Shortness Check Under a Few Kilobytes via Tensor Train Random Projections, p. 4](https://eprint.iacr.org/2026/2146.pdf#page=4) treats signed linear combinations without a Gaussian approximation. Here the common signs are averaged by exact counting or a transform. None of the papers supplies the specific digit estimates above.
