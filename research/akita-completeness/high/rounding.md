# Controlling rounding in the high response plane

[Statement and assumptions](argument.md) · [outward arithmetic](rounding.py) · [certificate](bounds.json) · [finite Lean steps](High.lean)

Fix one potential L3 candidate, before checking its success. Work on the [placement comparison](../placement/argument.md#consequence-for-the-selected-response), including the extension by the [two alternative placement tests](../seven/setup.md) where applicable. Discard T3 and other unused information. In this comparison the entire integer row 9 comes from balanced digits of its raw images. The translation keeps those images and fixes the other eleven input rows given the remaining labels. Replacing 8,192 field scalars by independent eight-digit words costs at most
$\delta=(2^{32}/q)^{8192}<1.001$, $q=2^{32}-99$, by injectivity. Use integer offsets here. A comparison giving only residues of the response modulo 32 would be insufficient.

## 1. The quantity to control

At each of 512 positions let $z$ be the unwrapped integer response in 128 coordinates and let $w_i=1,2,2,2$ periodically. The scalar magnitude is at most $12\cdot31\cdot16<q/2$. Define $u=\mathrm{bal}_{32}(z)\in[-16,15]$, $h=(z-u)/32$ even on trials that fail. Write $W,U,H$ for the weighted sums of squares of $z,u,h$ across all positions. Put $\ell=u+1/2$, $R_j=-\sum_i w_i z_i\ell_i$ at position $j$, and $R=\sum_j R_j$. With $D=224\cdot512$ and $B=224(31/2)^2=53816$,
$$
 R_j^2\le B W_j,\qquad 1024 H=W+U+\sum_{j,i}w_i z_i+2R
 \le W+U+\sqrt{DW}+2R .
$$
These identities follow from expanding the square and Cauchy–Schwarz. We seek a joint bound on $R$ large and $W\le W_0$. We never divide by the mass of this latter event.

Fix the labels and challenge tuple. In the comparison law $z_j=m_j+A X_j$, with independent centered uniform digits $X_j$ in $[-8,7]+1/2$. The integer matrix before centering is $A=C_9\psi$, signed weight-31 negacyclic convolution following trace packing. Each centered digit is a sum of independent signs scaled by $1/2,1,2,4$, of variance $85/4$. For any unit direction of the weighted vector, the centered projection thus has a subgaussian variance proxy bounded by
$$
 O=2\cdot31^2\cdot2\cdot85/4=81685.
$$
The factors use the maximum weight, the triangle inequality for signed rotations, and the squared operator norm of packing. The trace is at most $T=D\cdot62\cdot85/4$ since each convolution row has squared norm 31.

If the weighted norm of the mean exceeds $\sqrt{W_0}+\sqrt{304O}$, then $W\le W_0$ forces a downward deviation of at least $\sqrt{304O}$ along its direction, costing at most $e^{-152}<2^{-218}$. Otherwise
$$
 \mathbb EW\le V=\left\lceil(\sqrt{W_0}+\sqrt{304O})^2+T\right\rceil.
$$
In the rest of the argument this last inequality refers to the full independent-digit law.

## 2. Fourier estimates with a linear or quadratic multiplier

The centered periodic sawtooth $\ell$ has zero mean and normalized Fourier magnitudes $a_r=1/(2\sin(\pi r/32))$ for $1\le r<32$, by taking first differences. Its absolute sum is below 37. For each sign, $\sum a_r a_s<83$ over odd pairs with $r=\pm s\bmod16$. The script uses $\pi>3.141$ on the reflected interval and the degree-seven lower sine polynomial. For one input digit the character expectation has magnitude 1 at zero, 0 at nonzero even frequencies, and $1/(16|\sin(\pi r/32)|)$ at odd frequencies. Use $\rho=.638$ at $\pm1$ and $\rho^2$ at other odd frequencies.

Assign these four types costs $0,4,1,2$ respectively. For a product character of total cost at least $w$ and a polynomial $f$ of degree at most $d=1,2$ in the independent digits,
$$
 |\mathbb E f\chi|\le\|f\|_2 P_d(w),\qquad
 P_d(w)^2=\max_{0\le e\le d}\Pr\!\left[
 \mathrm{Bin}\left(\left\lfloor(w-4e)_+/2\right\rfloor,1-\rho^4\right)\le d-e\right].
$$

To prove this, expand each factor into its mean plus an orthogonal centered part. Distinct subsets of centered factors are orthogonal. Their squared norms give the law of independent inclusions with probabilities $1-|\mathbb E\chi_i|^2$. Only subsets of size at most $d$ can interact with $f$. Each of the $e$ nonzero even frequencies is forced, giving zero if $e>d$. Each cost-two odd factor has inclusion probability at least $1-\rho^4$. Pair cost-one factors with each other and count a pair once if either factor is included. Each pair now has the same lower probability, independently. Discard a leftover singleton and any surplus groups. This can only reduce the count and proves the bound by orthogonal projection and Cauchy–Schwarz.

Before the packing transpose, count one per odd frequency and two per even frequency nonzero modulo 16. The output cost is at least this number. For a singleton this follows immediately. Two odds yield a nonzero even output. Two evens with one nonzero modulo 16 also give at least one nonzero even output. In a mixed pair with even component nonzero modulo 16, the two odd outputs cannot both be $\pm1\bmod32$, by adding and subtracting them. The [exhaustion](test_high.py) covers all 1,024 pairs.

At one position put $\sigma_i^2=\mathbb E z_i^2$. Expansion of the fourth moment of a Rademacher sum plus a constant gives $\mathbb E z_i^4\le3\sigma_i^4$, hence $\|z_i z_l\|_2\le\sqrt3\sigma_i\sigma_l$. A single odd frequency costs at least 31. A single nonzero even frequency other than 16 produces at least 16 nonzero even factors, since each pair can cover at most two input sites and doubling the frequency is nonzero. At 16, the odd support size forces a singleton of the packing or an unpaired active endpoint giving two nonzero factors. Only exactly one active singleton can survive a linear multiplier, and then the coefficient of that input in $z_i$ is $\pm1$. Its absolute parity covariance is $1/2$ by pairing consecutive digits. Since $a_{16}=1/2$,
$$
 \sum_j\mathbb E R_j\le D/4+37 P_1(31)\sqrt{D V}=:\mu .
$$
The constant coefficient of $\ell^2$ is $85.25$, the parity coefficient vanishes by the reflection $z\mapsto-1-z$, and the absolute Fourier sum is at most $37^2$. Therefore
$$
 \mathbb E z_i^2\ell_i^2\le (85.25+37^2\sqrt3 P_2(31))\sigma_i^2<86\sigma_i^2
$$
for nonzero $\sigma_i$, with equality to zero otherwise. Cauchy–Schwarz gives the universal pair bound $86\sigma_i\sigma_l$.

## 3. Off-diagonal prices

Use the signed support $A_*$ in $\mathbb Z/256$ and $d(s)=31-|A_*\cap(A_*+s)|$ from [the single-row proof](../single/argument.md#2-two-frequencies-and-a-signed-shift). It is a set of size 31 without antipodes. Convolution rows are signed translates, up to a common reflection. For each fixed coordinate all other coordinates supply the 127 nonzero physical displacements with two lifts apiece.

All following costs multiply $\sigma_i\sigma_l$ for $i\ne l$.

* The parity pair $(16,16)$ costs at most $1/4$ by Cauchy–Schwarz. A mixed odd-even pair costs at least 31 in character weight. Two odd frequencies unmatched up to sign modulo 16 cost at least 62, counting odd exclusive sites and nonzero even overlaps. The common allowance for these terms is $b_0=1/4+\sqrt3\,37^2 P_2(31)$.
* For odd frequencies matching up to sign modulo 16, take the lift $s$ that cancels on the corresponding overlap. If there are $2a$ exclusive sites and $b$ common sites with the other relative sign, then $d(s)=a+b$. Their cost is at least $2a+2b$. Charge at most $\sqrt3\,83 P_2(2d(s))$ per lift.
* For two even frequencies to survive the quadratic multiplier there are at most two nonzero even factors after packing. Undoing the packing shows at most four pre-packing sites can be nonzero modulo 16. If exactly one frequency is 16, or neither relative sign matches modulo 16, this is impossible. With exactly one matching sign it requires $2a+b\le4$, so $d(s)\le4$ and the universal pair bound suffices.
* There is a separate case when both signs match, beyond the parity pair. Both frequencies belong to $\{8,24\}$. Here we can only force $2a\le4$ on the **unsigned** support. Thus the physical overlap is at least 29. At most $\lfloor930/29\rfloor=32$ nonzero physical shifts qualify, by counting ordered pairs on the unsigned support. The four coefficients have total absolute product mass 2. Charge $64$ once per row of the pair matrix.

For $k\le15$ let $N_k=2\lfloor930/[2r(31-rk)]\rfloor$ with $r=\lfloor15/k\rfloor$, and set $N_{16}=254$. These are the [proved cumulative counts](../single/argument.md#3-one-mask-cannot-nearly-match-too-many-shifts). Truncate the minimum signed gap to $g\le10$. Put zero mass below $g$, fill the cumulative bounds as early as possible and write the counts as $n_k$. The decreasing prices are $p_k=86$ for $k\le4$ and $p_k=\min(86,83\sqrt3 P_2(2k))$ through $k=16$. For each pair a whole-pair cap can replace an individual price because all other allowances are nonnegative. Larger gaps are charged as 16. Symmetry and $2xy\le x^2+y^2$ with weights at most two give
$$
 \sum_j\mathbb E R_j^2\le K_g V,\quad
 K_g=\left\lceil2(86+127 b_0+64+\sum n_k p_k)\right\rceil .
$$
The script rounds $\sqrt3$ upward to 1.733. For $g<10$ the [run count](../single/argument.md#3-one-mask-cannot-nearly-match-too-many-shifts) bounds class mass by $254\binom{128}g 2^g\binom{30}{g-1}/2^{129}\le2^{-b_g}$. Set $b_{10}=0$. No uniformity on the complete support shell is needed.

## 4. Exponential penalty and selection

For each certified pair $(a,c)$ in hundredths, $(8,65),(7,81),(6,111),(5,180)$, we have
$$
 e^{x-a x^2}\le1+x+cx^2 .
$$
The derivative of $(1+x+cx^2)e^{a x^2-x}$ has the sign of $x[2c-1+2a+(2a-c)x+2acx^2]$. The bracket is positive at zero, negative at 3 and positive at 16. Besides the minimum at zero, only the larger root can attain a lower value. Rational bisection brackets it, then an upper bound on the exponential at that bracket certifies the inequality.

Apply this inequality with $x=tR_j$ using $R_j^2\le BW_j$ and $t>0$. Multiply over independent positions, keeping the challenge fixed, to get
$$
 \mathbb E e^{tR-at^2 BW}\le \exp(t\mu+c t^2 K_g V).
$$
For $x_g=.694(218-b_g)$ minimize $v=aBW_0+cK_g V$ over the four choices before sampling and take $t=\sqrt{x_g/v}$. The event $W\le W_0$, $R>\mu+2\sqrt{x_gv}$ costs at most $e^{-x_g}$ at a fixed tuple. Multiplying by the gap mass gives at most $2^{-218}$ per class. Adding the large-mean case, the uniform single-candidate bound is $\delta\,11\,2^{-218}$.

Use the [twelfth likelihood moment and early nonce comparison](../nine/arithmetic.md), then a union over all 4,096 candidates. Charge the rank exception separately. The ideal mass for the cross-term event is at most
$$
4096(1.009)\,[2^{24}(\delta\,11\,2^{-218})^{11}]^{1/12}+2^{-6906}.
$$
Add the [low-plane allowance](../single/bounds.json) $2^{-207}+2^{-6906}$. Optionally add $4096e^{-150}$ for $W>W_0$ on supports satisfying the [Gram test](../joint/argument.md). This last bound is direct under the ideal setup since it conditions on the actual input and support before the fresh signs. The combined mass is below $2^{-182}$. All bounds refer to intersections with the stated class. No conditional uniformity of successful nonces is used.

## 5. Reverse implication

The same absolute drift and second-moment estimates apply to $-R$. If $U\le11000000$ and $H\le850000$, then
$$
 W\le(\sqrt{1024\cdot850000}+\sqrt{11000000})^2\le1077097727.
$$
Use that ceiling in the penalty bound for $-R$. The [reverse certificate](bounds.json) gives $-R\le57172308$ except for the same joint error as in a single forward calculation. By the exact identity, $U\ge0$ and Cauchy–Schwarz,
$$
 W\le1024\cdot850000+\lceil\sqrt{114688\cdot1077097727}\rceil+2\cdot57172308
 =995859030<996000000.
$$
Thus the mass of a selected response with $W\ge996000000$ and $H\le850000$ is below $2^{-182}$, including the low tail. This bound is averaged over the same setup and ideal tapes as the forward estimate. It supplies no frequency for large $W$ by itself.
