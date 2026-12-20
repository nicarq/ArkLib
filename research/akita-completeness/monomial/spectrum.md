# Magnitudes of one digit phase

Put $Q=2^{32}$, $q=Q-99$ and $\psi(t)=\exp(2\pi i t/q)$. A different fixed nontrivial character only rescales the uniform coefficients. Use the [eight ordinary digits](../excess/argument.md#the-digit-spectrum) of $99+x$. For uniform $a\in F^8$ and a fixed frequency $\xi$, translate the input by 99. Up to a unit scalar, $q\widehat h_a(\xi)$ is
$$
 P(a')-J(a'),\qquad a'_j=a_j-16^j\xi,
$$
where
$$
 P(u)=\prod_{j=0}^7 \sum_{b=0}^{15}\psi(bu_j),\qquad
 J(u)=\sum_{0\le x<99}\psi\big(\langle\operatorname{digits}(x),u\rangle\big).
$$
This follows by filling out the entire hexadecimal grid and subtracting the first 99 representatives. The eight coordinates of $a'$ are independent uniform. By orthogonality $\mathbb E|J(a')|^2=99$. For **fixed** $a$, the Fourier error $J/q$ as $\xi$ varies is the transform of 99 unit entries with distinct addresses. Its Euclidean norm is $\sqrt{99/q}$ by Parseval.

## A finite upper distribution

For a single uniform field element $u$, put
$$
 d(u)=\tfrac1{16}\left|\sum_{b=0}^{15}\psi(bu)\right|
     =\prod_{k\in\{1,2,4,8\}}|\cos(\pi k u/q)|.
$$
Let $Y=|P(a')|/Q$, the product of eight independent such variables. The following calculation upper bounds expectations of nonnegative increasing functions of $Y$.

Fold $u/q$ by reflection to $[0,1/2]$ and use the $2^{15}$ intervals of width $1/N$ for $N=2^{16}$. Each has probability at most $2Q/(Nq)$ since each unfolded interval contains at most $\lceil q/N\rceil=Q/N$ points. In interval $i$, put $j=ki\bmod N$. The distance of $ku/q$ to an integer is at least $\min(j,N-j-k)/N$ since $k$ divides $N$. For that distance lower bound $x$, use
$$
 |\cos(\pi k u/q)|\le \cos(3.14159x)
 \le 1-\frac{z^2}{2}+\frac{z^4}{24}-\frac{z^6}{720}+\frac{z^8}{40320},
 \qquad z=3.14159x .
$$
The inequalities use monotonicity and the alternating series. [The checker](envelope.py) multiplies these rational bounds and rounds up in units of $2^{-60}$.

Assign the interval to an index $j$ between zero and 1,080 with $d\le(63/64)^j$. Find it using powers rounded **down** at each step. Convolve the counts three times by squaring, adding indices with saturation at 1,080. This still gives an upper bound on the product. In evaluating each resulting sum round the powers **up**. Use the single-digit estimate before saturation of the product to bound the full mean. The [computed bounds](envelope.log) are
$$
 16\mathbb E d<2.131,\qquad Q(\mathbb E d)^8+10<434.
$$
These include the excess mass from enlarging each interval. In particular every fixed Fourier coefficient has mean magnitude below $434/q$.

## Shortening two spectra

Take $s=1/2048$. At each frequency use the phase of the full-grid coefficient, including its input translation, and retain magnitude $(Q/q)(Y-s)_+$. Take zero when the full-grid coefficient is zero. This defines a function $p_a$ by Fourier inversion. The operation commutes with translating the **function** provided the approximation receives the same translation. We do not change the digits of the actual input.

The integer convolution also gives
$$
 Q\,\mathbb E(Y-s)_+<68,\qquad
 (Q^2/q)\mathbb E\min(Y,s)^2<(0.193-1/5000)^2.
$$
Thus the retained magnitude has mean below $68/q$ at every frequency. The second bound controls the mean squared norm of the discarded part of the full-grid approximation by Parseval, summing over the $q$ frequencies. For the distance to $h_a$ add $\sqrt{99/q}<1/5000$ in norm. Cauchy–Schwarz gives mean distance below $0.193$. Pointwise the retained function has norm at most the full-grid norm, which is at most $1+\sqrt{99/q}$ by the same triangle inequality.

## Two logical sides

When the setup pairs two octets, the two translated coefficients at fixed frequencies have arguments $u$ and $\sigma u+\delta$ for uniform $u\in F^8$, $\sigma^2=-1$, with fixed $\delta$. We need an upper envelope for $|P-J|$ of small frequency support on this octet space.

In one variable use
$$
 K(t)=L^{-1}\left|\sum_{j=0}^{L-1}\psi(jt)\right|^2,\qquad L=32768 .
$$
It has mean one. Its normalized Fourier coefficients on $|j|<L$ are $1-|j|/L$, with all others zero, by counting pairs. Convolve $16d$ with $K$ and add $120/L$. The result majorizes $16d$ since convolution of the underlying exponential sum changes it in absolute value by at most $\sum_{j<16} j/L$ and $K$ is nonnegative. Multiply these eight nonnegative envelopes. Separately convolve $|J|$ with the product kernel and add $99\cdot21/L$. Each of its 99 underlying characters uses at most digit 15 and digit 6 in the two low positions, so the lost multiplier is at most $21/L$ by $1-(1-a)(1-b)\le a+b$ for $a,b\ge0$.

The sum $B$ of these two envelopes dominates $|P-J|$. Its mean is at most
$$
 (2.131+120/L)^8+10+99\cdot21/L <448.
$$
In each octet coordinate its frequencies have absolute value below $L$. For any two such integers $j,k$ a relation $j+\sigma k=0$ in the field implies $q\mid j^2+k^2$. Since $2(L-1)^2<q$, both vanish. Consequently
$$
 \mathbb E_u B(u)B(\sigma u+\delta)=(\mathbb E_u B(u))^2
$$
by Fourier orthogonality in each of the eight coordinates. This proves the [matched coefficient estimate](README.md#a-list-of-affine-directions) without assuming independence of the logical sides.
