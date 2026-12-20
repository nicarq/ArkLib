# Two interiors and one endpoint on a monomial line

Use the [four-half comparison](../monomial/README.md) on the same shared setup. On one varying sign, suppose the only moving retained words are the two halves of each of two interiors and one endpoint half. Suppose their moving components are monomial multiples of the first interior. The mean absolute bias, including all choices of this kind for one physical output and one fixed nonzero character, is below $2^{-133}$. The direction and offsets may depend on the setup. All the active target multipliers must have been exposed.

After the permutations of the positions, every scalar average has two factors of the form
$$
 H(x)=h_a(\lambda x+b)h_c(\sigma\lambda x+d),\qquad
 \lambda\ne0,\qquad \sigma=\pm983270775,\qquad \sigma^2=-1,
$$
and a fifth factor $h_e(\lambda' x+b')$ with nonzero slope. The five octets are independent uniform on the original tape. The five offsets are arbitrary. All estimates before the final assignment count use fixed slopes.

## Combining two approximations

Take $U$ to be the first pair and $V$ to be the conjugate of the product of the second pair and the endpoint. Adjust a constant phase so that their normalized inner product equals the absolute bias $z$. Let $P,R$ replace the two pairs in $U,V$, keeping the phase and endpoint. Both $U,V$ have norm one. Write
$$
 L=\tfrac12\left(\|U-P\|_2^2+\|V-R\|_2^2\right),\qquad K=|\langle P,R\rangle|.
$$
Then
$$
 z^2\le \tfrac14+2(L+3K/5).
$$
Indeed use the positive definite matrix with diagonal one and off-diagonal $r\in[0,3/5]$ on the two copies of the function space. Completing the square in $(P,R)$ with linear term $-2\operatorname{Re}(\langle U,P\rangle+\langle V,R\rangle)$ gives
$$
 L+rK\ge1-\frac{1-rz}{1-r^2}.
$$
For $z\le15/17$, set $r=z/(1+\sqrt{1-z^2})$. The fraction is $(1+\sqrt{1-z^2})/2\le9/8-z^2/2$ by the tangent at $z^2=3/4$. For $z\ge15/17$ use $r=3/5$. The same inequality reduces to $(8z-7)(z-1)\le0$.

Below we obtain $\mathbb E L<0.22172$ and $\mathbb E K<0.037232$, including when the offsets maximize $z$. Thus the mean square of that maximum is below $739/1000$. The [two-use Cauchy–Schwarz argument](../monomial/Reuse.lean) gives $(739/1000)^{512}$ on the 1,024 coordinates. There are two signs, $\binom72$ pairs of interiors, two endpoints, and at most $(1024q)^2$ choices of the other two monomials relative to the first interior. The resulting bias bound is
$$
 84(1024q)^2(739/1000)^{512}<2^{-133}.
$$
Each possible test uses its indicator before dropping it and summing over these assignments.

## Shorten the spectrum before restricting to the line

Put $Q=2^{32}$ and $q=Q-99$. Fill the 99 missing representatives of each digit phase as in the [single-phase spectrum argument](../monomial/spectrum.md). This adds one unit entry at each of 99 addresses. The filled function has absolute value at most two. For a pair, let $H_0$ use both filled functions. Its distance to $H$ in normalized $L^2$ is at most $3\sqrt{99/q}$ by replacing the functions one at a time. Also $\|H_0\|_2^2\le1+15\cdot198/q$.

Before identifying frequencies on the line, expand the product of the two filled functions in frequencies $i=(\xi,\eta)\in F^2$. Write its coefficients, including the offset phases, as $F_i$. Their magnitudes are
$$
 |F_i|=(Q/q)^2 Y(u),\quad Y(u)=\prod_{j=1}^{16}d(u_j/q),\quad
 d(x)=\prod_{l\in\{1,2,4,8\}}|\cos(\pi l x)|.
$$
For fixed $i$, $u$ is uniform on $F^{16}$. Its two blocks are $a-(16^j\xi)_{j<8}$ and $c-(16^j\eta)_{j<8}$. Define $\alpha=1-2^{-16}$, $T=76657$, $t=\alpha^{8T}$. Keep the original complex phase but reduce the magnitude to
$$
 |G_i|=(Q/q)^2(Y(u)-t)_+.
$$
Sum these terms at their original frequencies $\lambda(\xi+\sigma\eta)$ on the line to obtain the pair approximation.

The numerical bounds below give
$$
 q^2\mathbb E|G_i|<607,\qquad
 q^2\mathbb E|F_i-G_i|^2<0.163058.
$$
For $K$, the triangle inequality over the two pairs and the endpoint removes all offset phases. Each choice of the four pair frequencies specifies a unique endpoint frequency. Independence of the five octets and the [single-phase bound](../monomial/spectrum.md) therefore give $\mathbb E K\le607^2\cdot434/q$.

Different two-dimensional frequencies can coincide on the line. For each $i$, the other frequencies with the same image are
$$
 i'=i+(\delta,\sigma\delta),\qquad \delta\in F^\times.
$$
Put $G_i=w_i F_i$ with $0\le w_i\le1$. In the squared norm of the residual, the off-diagonal coefficient relative to the filled product's squared norm changes by $-w_i-w_{i'}+w_iw_{i'}$, of magnitude at most $w_i+w_{i'}$. The original off-diagonal sum is $\|H_0\|_2^2-\sum_i |F_i|^2$. The second term has expectation $(Q/q)^2\ge1$ by orthogonality in the two independent octets. Thus
$$
 \mathbb E\|H_0-P\|_2^2\le0.163058+15\cdot198/q+2A,
 \qquad A=\sum_i\sum_{\delta\ne0}\mathbb E|G_i|\,|F_{i'}|.
$$
All estimates here hold for the chosen offsets even if the choice reads the five octets. The calculation gives $A<0.029106$. The right hand side is below $0.221271$. The replay uses the unrounded sums to check the slightly sharper $0.22127$. Add $3/6400$ in root mean square for the missing representatives, since $99\cdot6400^2<q$. This gives the claimed bound for either pair's expected squared error.

## Finite calculation

[The integer replay](five.py) uses $M=2^{18}$ equal cells in $[0,1)$. Each contains at most $Q/M$ points of the $q$-grid. Choose $J_i$ such that $D_i=\alpha^{8J_i}$ majorizes $d(x)$ throughout cell $i$. For a cosine factor with multiplier $l$, the distance to an integer on cell $i$ is at least $\min(z,M-z-l)/M$ with $z=li\bmod M$. The factors are bounded using the degree-twelve upper Taylor polynomial on the first quadrant, with the lower bound for $\pi$ checked in the script. Reflect to fill the second half of the cells.

Use the histogram of $J_i$ and convolve it with itself four times. Only sums $J<T$ need their exact counts. This gives the retained mass from $(\alpha^{8J}-t)_+$. For the squared residual use the full sixteenth power of the summed digit squares and subtract the contribution $(\alpha^{16J}-t^2)_+$ for $J<T$. Both summands being bounded, $\min(Y,t)^2$ and $(Y-t)_+$, are increasing in the original product. The grid payment is $(Q/(Mq))^{16}$. Packed decimal integers compute the convolutions with blocks wide enough that carries cannot reach a neighboring coefficient. The script traps any inexact multiplication.

### The off-diagonal sum

For the displacement in the octets put $v=(16^j,\sigma16^j)_{j<8}$ in the same two-block order, changing the sign of $\delta$ if necessary. The desired sum is
$$
 A=q^2(Q/q)^4\sum_{\delta\ne0}
 \mathbb E_u (Y(u)-t)_+Y(u+\delta v).
$$
Replace each coordinate of $u/q$ by its cell $i$ and write $l$ for the cell of that displacement coordinate divided by $q$. Use $D_i$ in the first product and $D'_{i+l}=\max(D_{i+l},D_{i+l+1})$ in the second, with cells taken cyclically. These substitutions and the grid payment occur before expanding any signed terms.

For an integer $J$ equal to the sum of the sixteen first indices $J_i$, use
$$
 (\alpha^{8J}-t)_+
 \le\alpha^{15J-7T} W(T-J),
$$
where $p=73728$ and
$$
 W(r)=10^{-6}\left[C+2\sum_{n=1}^8
 \big(a_n\cos(2\pi nr/p)+s_n\sin(2\pi nr/p)\big)\right].
$$
The integers $C,a_n,s_n$ are the arrays in the script. To prove this inequality it suffices to check $W(r)\ge\max(\alpha^{7r}-\alpha^{15r},\alpha^{7(r+p)})$ for $0\le r<p$. Indeed a negative argument requires only nonnegativity, and for a nonnegative argument exceeding the first period the second term suffices. The replay verifies all residues.

Define the circular correlations
$$
 B_n(l)=\frac{16Q}{Mq}
 \left|\sum_{i=0}^{M-1}\alpha^{15J_i}
 e^{2\pi i n J_i/p} D'_{i+l}\right|.
$$
Let $l(y)=\lfloor M(y\bmod q)/q\rfloor$ and
$$
 S_n=\sum_{\delta\ne0}\prod_{j=1}^{16}B_n(l(\delta v_j)).
$$
Factoring the sixteen cell sums for each harmonic and using the triangle inequality gives
$$
 A\le (Q/q)^2\alpha^{-7T}10^{-6}
 \left(CS_0+2\sum_{n=1}^8\sqrt{a_n^2+s_n^2}\,S_n\right).
$$
Here $16^{16}=Q^2$. The replay enlarges $(Q/q)^2$ to $(Q/q)^4$.

### Rounding and counting

Real powers have interval bounds on a grid of step $2^{-132}$ by rounding each multiplication both ways. For a table of length $p$, the degree-twenty upper Taylor polynomial gives the first quadrant of cosine, followed by reflection and rotation. With scale $B=2^{36}$, the angle error and Taylor remainder together cost less than one unit. Rounding costs another. The check of $W$ subtracts both units from each trigonometric term with its absolute coefficient.

For $B_n$, store the real and imaginary parts of $\alpha^{15J_i}e^{2\pi i nJ_i/p}$ on the same grid of step $1/B$. Each component has error at most $4/B$, including multiplication and rounding. Each shifted digit has error at most $2/B$. Thus a complex product has error at most $10/B$ since the original complex number and rounded digit have modulus at most one. The integer calculation adds $10MB$ after summing at scale $B^2$. The circular correlations are ordinary packed integer convolutions after reversing one input and translating its entries by $B$ to make them nonnegative. Undo this translation before taking the modulus.

Round each table upward at scale $2^{30}$ and take the larger value at $l$ and $M-1-l$. Majorize this value by a power of $1-1/8192$ using the downward-rounded power table. [The counter](aliases.cpp) sums the sixteen exponents for each displacement. Its frequency histogram uses upward-rounded powers to finish the bound. Multiplication by $\sigma$ acts in orbits of four on nonzero displacements. The reflected tables give the same product at each member. Exactly one has both $\delta$ and $\sigma\delta$ in the lower half. The counter uses these and the script checks that the total multiplicity is $q-1$ after multiplying by four.

For $0<x<q$ the counter writes $\lfloor 2^{64}x/q\rfloor$ as two 32-bit parts. These are $x+\lfloor99x/q\rfloor$ and $r+\lfloor99r/q\rfloor$ with $r=99x\bmod q$. Taking 18 bits after each shift by four reads the exact cells of $16^j x$ for $0\le j<8$.

## Checking the estimate

From the research directory run `bash five/check.sh` with Lean 4.36.0, Python 3 and a C++17 compiler. [Projection.lean](Projection.lean) proves the real inner product inequality above, the optimization over $r$, the bound on the off-diagonal weight and the last scalar inequality. Use the real part of the complex inner product, normalized by the size of the domain, for that application. [The audit](axioms.log) covers five declarations. The calculation of the pair spectrum and its application to the shared setup also use written mathematics.

[The replay](five.log) rounds displayed upper bounds up to trillionths. [Independent checks](controls.log) cover ordinary convolution, cyclic correlation, the displacement indices, the trigonometric tables, the projected frequencies and the geometric inequality. The proof uses the integer inequalities in [five.py](five.py).
