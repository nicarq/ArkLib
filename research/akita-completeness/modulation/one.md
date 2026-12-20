# One moving interior and an endpoint with an arbitrary character

Let $Q=2^{32}$, $q=Q-99$, $F=\mathbb F_q$, $\sigma=\pm983270775$, and $h_a(x)=\psi(a\cdot D(x))$. Here $D(x)$ lists the eight ordinary hexadecimal digits of $99+x$ on $0\le x<q$ and $\psi$ is a fixed nontrivial additive character. All averages over $F$ use normalized counting measure.

For fixed $\lambda\ne0$ and independent uniform octets $a,b,e$, define
$$
 Z=\max_{c,d,\xi}\left|\mathbb E_x h_a(x)h_b(\sigma x+c) h_e(\lambda x+d)\psi(\xi x)\right|.
$$
Then $\mathbb E Z^2<0.57$. The maximum permits the offsets and the linear character to depend on all setup entries. Translating $x$ also permits an offset on the first factor.

## An average of sixteen translations

Write $U=h_a(x)h_b(\sigma x+c)$ and $V=\overline{h_e(\lambda x+d)\psi(\xi x)}$. Let $u$ range over the sixteen signed standard basis vectors in eight coordinates. Put $r(u)=\sum_j16^j u_j$ and $t(u)=r(u)/\lambda$. The operator
$$
 A f(x)=\mathbb E_u \psi(e\cdot u+\xi t(u)) f(x+t(u))
$$
is self-adjoint because the steps occur in opposite pairs. At the maximizing parameters,
$$
 Z=|\langle U,V\rangle|\le \|AU\|_2+\|(1-A)V\|_2.
$$
For $V$ the tilt cancels and the offset disappears by translation. Averaging over $e$ asks whether the digit difference equals $u$ for $A$, or $u+v$ for $A^2$, with $v$ another independent step. For any such integer vector $w$ the count is between $\prod_j(16-|w_j|)-198$ and $\prod_j(16-|w_j|)$. Count all pairs of digit vectors differing by $w$, then delete pairs with either address among the missing 99. Every remaining pair realizes the required field translation. Orthogonality over $F$ forces equality over the integers since the differences are small. For $m=15/16$ this gives
$$
 \mathbb E\|(1-A)V\|_2^2
 \le 1-2(mQ-198)/q+(Q/q)(m+7m^2)/8 < 0.107^2 .
$$
The two steps choose the same digit with probability $1/8$. In this case the mean fraction is $(1+14/16)/2=m$.

For $U$, expand $A^2$ and discard the scalar phases. Zero steps cost $1/16$. The other terms use
$$
 C(t)=\mathbb E_{a,b}\sup_c
 \left|\mathbb E_x g_{a,t}(x)g_{b,\sigma t}(\sigma x+c)\right|,
 \qquad g_{a,t}(x)=h_a(x+t)\overline{h_a(x)} .
$$
We prove below that their weighted mean is at most
$$
 (Q/q)^2(0.19+2\cdot0.094)+(2+1/3000)/3000 .
$$
Consequently $\mathbb E\|AU\|_2^2<0.647^2$. Minkowski in the setup variables gives $\mathbb E Z^2<(0.647+0.107)^2<0.57$.

## Carry paths for a derivative

Use the address $z=99+x$ and take $0<t<q$ in this section. For $z+t<Q$ the digit difference comes from adding $t$ with final carry zero. Otherwise it comes from adding $t+99$ with final carry one. Extend each of these two sums to the full grid $0\le z<Q$ subject only to its own final carry. Push the entries back to $F$ at $z-99$ by addition at coincident addresses. The first sum adds the 99 entries with $0\le z<99$. The second adds the 99 entries with $Q-t-99\le z<Q-t$. Each list uses distinct field addresses, so the normalized $L^2$ difference is at most $2\sqrt{99/q}<1/3000$. Replacing both functions in the correlation costs at most $(2+1/3000)/3000$ by Cauchy–Schwarz. This estimate is uniform in $c$.

For each of the additions fix a path of carries starting at zero. Its digit choices form a product of intervals. At a digit $k$ of the addend with incoming carry $r$, the lengths for outgoing carries zero and one are $16-k-r$ and $k+r$. The digit difference equals $k+r$ minus sixteen times the outgoing carry. Distinct paths in one branch give distinct digit differences. The branches differ in their integer weighted sums, which are $t$ and $t-q$. The corresponding octet characters are therefore orthogonal.

Let $R_t(\nu)$ be the root mean square over $a$ of the extended function's normalized Fourier coefficient. Orthogonality makes $R_t(\nu)^2$ the sum over paths of the squared Fourier magnitudes of their rectangles. Fourier inversion and independence of $a,b$ bound the extended contribution by
$$
 \sum_{\nu\in F} R_t(-\sigma\nu) R_{\sigma t}(\nu).
$$
This bound removes $c$ before integration.

### Nonzero frequencies

For real $x$ set $S_k(x)=\sum_{d=0}^{k-1}\exp(2\pi i d x)$ and
$$
 f(x)=\frac1{16}\max_{0\le k\le8}\sqrt{|S_k(x)|^2+|S_{16-k}(x)|^2}.
$$
At each digit the sum of squares over the two outgoing carries is at most $16^2 f(x)^2$. Drop the final carry constraint separately in each branch. Multiplying the bounds by backwards induction and summing both branches gives
$$
 R_t(\nu)\le \sqrt 2 (Q/q)\prod_{j<8} f(16^j\nu/q).
$$
The integer calculation in verify.py and aliases.cpp proves
$$
 \sum_{\nu\ne0}\prod_{j<8} f(16^j\nu/q) f(16^j\sigma\nu/q)<0.094.
$$

The calculation uses $M=2^{18}$ equal cells in a period. At a cell midpoint compute the squared sums by
$|S_k(x)|^2=k+2\sum_{d=1}^{k-1}(k-d)\cos(2\pi d x)$.
Reflect cosine arguments onto $[0,\pi]$. If the reflected position lies between two midpoints, take the smaller argument. On the first quadrant use $3.14159<\pi$ and the degree-eight upper Taylor bound. On the second quadrant take minus the degree-ten lower Taylor bound at the complementary argument, using $\pi<3.14160$. Round each cosine up in units $2^{-84}$. Recenter each exponential sum at its middle index. Its derivative has modulus at most $\pi k^2/2$. The triangle inequality for the two components gives $f$ Lipschitz constant at most $8\pi$. Add $13/M$ to the midpoint bound to cover the cell, and use $f\le1$.

Majorize each cell by a power of $1-2^{-14}$ using powers rounded down at scale $2^{84}$. The counter in five/aliases.cpp, copied here, histograms the sum of the sixteen exponents. Reflection and $\sigma^2=-1$ reduce the enumeration to the unique member of each orbit with both $\nu$ and $\sigma\nu$ in the lower half. The top and bottom 32 bits of $\lfloor 2^{64}x/q\rfloor$ are $x+\lfloor99x/q\rfloor$ and $r+\lfloor99r/q\rfloor$ for $r=99x\bmod q$. Shifting this bit string by $4j$ gives the correct cell at every digit. The final histogram sum uses powers rounded up.

### Zero frequency

Write $B_k$ for the matrix with rows $((16-k)^2,k^2)$ and $((15-k)^2,(k+1)^2)$. For $s$ in $[0,Q)$ let $T(s)$ multiply the eight matrices for its digits in low-to-high order. Define
$$
 P(t)=Q^{-2}(T(t)_{00}+T(t+99)_{01}).
$$
The path formula gives $R_t(0)=(Q/q)\sqrt{P(t)}$. Reversing each full-grid pair exchanges the two branches at $t$ with the opposite branches at $q-t$. Thus $P(t)=P(q-t)$.

Take $J(t)=\lceil 2^{24}P(t)\rceil$ and $B(t)=J(t)J(\sigma t)$. Conditioned on a nonzero step of $A^2$, the absolute integer shifts $s$ are $2\cdot16^i$ of weight one, and $16^i\pm16^j$ for $i>j$ of weight two. Their total weight is 120. Signs give the same bound. The check in cutoff.cpp proves, for every $\rho\ne0$,
$$
 \sum_s w_s B(\rho s)\le120\lfloor 2^{48}(19/100)^2\rfloor .
$$
Indeed if an individual term exceeds the unweighted threshold, $\rho$ must be $t/s$ for such a $t$. The counter visits all 1,073,741,799 orbits of $t$ under multiplication by $\sigma$. It checks all 64 possible denominators for the 35,794 orbits exceeding the threshold. Other ratios satisfy the inequality term by term. The table stores four-digit products. Each entry is at most $2^{32}$ since the sum of counts of all paths is $16^4$. Products of two table entries and their sums use 128 bits. The final ceiling is a right shift by 40 after adding $2^{40}-1$. Each $J$ is at most $2^{25}$ and the weighted product sum fits in 64 bits. Taking the quadratic mean with $\rho=1/\lambda$ gives the required $0.19$.

## Applying the scalar estimate to a line

Choose the line from the affine directions, then take parallel cosets. Hold the multipliers of all moving retained halves fixed. Every other retained scalar is constant along this line. Its packed digit vector is therefore constant, even if its multiplier still varies. The product with its affine multiplier contributes only an affine phase on the line. The same holds for any linear character of the source. If the line is specified in the image, lift a linear section to the source and average on its parallel cosets. The uniform source gives a uniform line parameter on each such coset because these are cosets of one fixed linear subspace. This argument requires the observation fiber to be affine before selection. It makes no assertion about a nonlinear conditional distribution.

A nonzero monomial multiplier permutes coordinates and rescales each by a nonzero field scalar. The high half of the interior moves by $\sigma$ times its low half on the chosen sign. Every scalar character on the free 1,024-word line is a product of linear characters, one per coordinate. The full conditional bias is bounded pointwise by a product of 1,024 copies of $Z$. Each uses octets from three distinct retained halves. The octets are independent across those halves on the original unconditioned tape. Within a half, each independent setup input occurs in at most two octets, at raw positions $k,k+64$ in the paired case. Apply the two-use Cauchy–Schwarz calculation of monomial/README.md. The mean of the product is at most $(0.57)^{512}$ for each fixed assignment. The number of assignments is at most $2\cdot7\cdot2\cdot1024q$, including both interior signs and either endpoint. Drop the assignment indicator only after bounding its conditional bias. The summed mean is below $2^{-368}$ per fixed physical output and fixed nonzero character. No uniformity of exposed octets conditional on the observations is required.

## Replay

Run `bash modulation/check.sh` from the research directory. It builds both counters in a temporary directory and compares their outputs and the small-grid controls with the stored logs. The C++ counters use unsigned 128-bit arithmetic.
