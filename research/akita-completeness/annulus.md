# A finite upper bound on spectral mass in a thin annulus

This is the analytical part of [the covariance calculation](proof.md). The calculations use the two fixed signed sparse families from Akita Appendix H. The proof is written mathematics. The accompanying Python programs verify the finite arithmetic. This page specifies the argument independently of their implementation.

## A positive radial test

Write $X=\sum_{j=0}^{d-1} c_j \exp(i\pi j/d)$, with uniform random disjoint supports and independent signs on the full shell. Use $R$ for the paper's threshold and $T$ for our integration limit. Set $\epsilon=h/2^{48}$. Let $J_0$ be the angular mean of $\cos(t\cos\theta)$ and put $J_1=-J_0'$. We use the [integral representation](https://dlmf.nist.gov/10.9), the [Bessel equation](https://dlmf.nist.gov/10.2) and the [derivative identities](https://dlmf.nist.gov/10.6).

For $0\le t\le T$ set $w(t)=1-3t/(2T)+t^3/(2T^3)$, and set $w=0$ above $T$. Define
$$ K(r)=\int_0^T t w(t) J_0(Rt)J_0(rt)\,dt. $$

The normalized overlap volume of two 3-dimensional balls of radius $T/2$ at distance $t$ is $w(t)$. This follows by integrating two spherical caps of height $(T-t)/2$. For displacements in the horizontal plane, slice both balls at each height. The overlap is an integral of planar disc autocorrelations. Its two-dimensional Fourier transform is therefore an integral of squared Fourier magnitudes, hence nonnegative. All functions being integrated here have compact support before transformation. In radial coordinates this gives $\int_0^T tw(t)J_0(t|v|)\,dt\ge0$ for every planar vector $v$. Average over $v$ equal to the sum of two independently rotated vectors of lengths $r$ and $R$. The angular characteristic functions multiply, which proves $K(r)\ge0$ everywhere.

## Lower bound in the annulus

Put $f=\sqrt{x}J_0(x)$ and $q=1+1/(4x^2)$. The Bessel equation gives $f''=-qf$. Thus
$$ (f^2+f'^2/q)'=-q'f'^2/q^2\ge0. $$
At $x=1$ the left-hand quantity before differentiation is at least $J_0(1)^2\ge9/16$ by $\cos t\ge1-t^2/2$. For $x\ge10$,
$$ \frac9{16} \le qf^2+f'^2
 =x(J_0^2+J_1^2)-J_0J_1+J_0^2/(2x)
 \le (1+1/(2x)+1/(2x^2))x(J_0^2+J_1^2). $$
Consequently $x(J_0^2+J_1^2)\ge0.52$. No monotonicity of that last expression is assumed. Differentiating the right side below with $J_1'=J_0-J_1/x$ proves
$$ \int_0^b tJ_0(Rt)^2\,dt = \tfrac12 b^2 (J_0^2+J_1^2)(Rb)\ge0.26b/R \quad(Rb\ge10). $$
Integration by parts against $-w'\ge0$, with $\int_0^T w=3T/8$, loses at most $10/R$ from $\int b(-w'(b))\,db$ on the omitted interval. Both $|J_0|$ and $|J_0'|$ are bounded by 1 by angular averaging. Since $\int_0^T t^2 w(t)\,dt=T^3/24$, we have
$$ K(r)\ge D=\frac{0.26}R\left(\frac{3T}8-\frac{10}R\right)-\epsilon T^3/24
 \quad\text{if } |r-R|\le\epsilon. $$
Both calculations check $D>0$. In particular the required probability is at most $\mathbb E K(|X|)/D$.

## Low frequencies by exact moments

Let $N_{u,v}=\binom du\binom{d-u}v$ and $P_{u,v,k}=N_{u,v}\mathbb E|X_{u,v}|^{2k}$, where the two counts are $u,v$. For $k<d$ the moment of the projection along any unit direction agrees with its angular mean. Indeed the signed shell is invariant under multiplication by $\exp(i\pi/d)$, and only angular harmonics of order at most $2k$ appear. Only the constant survives a full cycle of $2d$ rotations. The same statement holds for the uniform set of single directions with a random sign.

For a fixed projection write $z_j=t\cos(\theta-j\pi/d)$. The bivariate generating function
$$ G(U,V)=\prod_{j=0}^{d-1}(1+U\cos z_j+V\cos(2z_j)) $$
sums characteristic functions with disjoint positions and fair signs. Through powers $t^{2k}$ with $k<d$, its coefficient of $U^uV^v$ is $\sum_k P_{u,v,k}(-t^2/4)^k/(k!)^2$. For the logarithmic derivative use $H_{i,j,l}=\mathbb E(\sum_{r=1}^i e_r+2\sum_{r=1}^j f_r)^{2l}$ for independent fair signs. These auxiliary signs arise from powers of cosines at one position. Doubling a magnitude multiplies a projection by two. It does not replace $\theta$ by $2\theta$. Hence the same angular bound $k<d$ applies.

Apply $U\partial_U+V\partial_V$ to the product using $G\partial\log G$. The power sums come from expanding $\log(1+U\cos z+V\cos(2z))$. The recurrence for $u+v>0$ is
$$
(u+v) P_{u,v,k}
=d \sum_{\substack{i\le u,\ j\le v\\i+j>0}}
 (-1)^{i+j+1}\binom{i+j}i
 \sum_{l=0}^k \binom kl^2 H_{i,j,l}P_{u-i,v-j,k-l}.
$$
The initial row is $P_{0,0,k}=\mathbf 1_{k=0}$. [moments.py](moments.py) evaluates this recurrence. [verify_moments.py](verify_moments.py) replaces each cosine by cosine minus one, uses a single-variable logarithmic derivative and central differences, then puts the unused constant positions back by a binomial transform. Both give identical integers.

Let $U_0$ be an independent uniform complex number of modulus one. Then $\mathbb E_{U_0} J_0(t|X+R U_0|)=J_0(t|X|)J_0(tR)$. By expanding the two conjugate powers,
$$ B_k=\mathbb E|X+R U_0|^{2k}=\sum_{j=0}^k\binom kj^2 R^{2(k-j)}P_{a,b,j}/N_{a,b}. $$
For even $n$, the cosine polynomial ending at degree $2n$ is an upper bound on the whole real line. To see this, start from $1-\cos x\ge0$ and integrate twice repeatedly, reversing the sign at each step. Average over the angle for $J_0$. A large worst-case Taylor remainder cannot invalidate this pointwise upper bound. With exact rational arithmetic the integral over $[0,L]$ is thus at most
$$
\sum_{k=0}^n \frac{(-1)^k B_k L^{2k+2}}{4^k(k!)^2}
 \left(\frac1{2k+2}-\frac{3L}{2T(2k+3)}+\frac{L^3}{2T^3(2k+5)}\right).
$$
The second computation obtains these coefficients by convolution of the two Bessel series, truncated by total degree.

## High frequencies by a planar integral

Let $\phi(\xi)=\mathbb E\exp(i\xi\cdot X)$ and $m(\xi)=d^{-1}\sum_j \cos(\xi\cdot u_j)$ for the planar unit directions $u_j$. Denote $m(k\xi)$ by $m_k$. The angular mean of $\phi$ at radius $t$ equals $\mathbb E J_0(t|X|)$. Drop $w$ and $J_0(Rt)$ after taking absolute values. Rotation by $\pi/d$ and reflection preserve the shell. The high integral is bounded by $2d/\pi$ times the planar integral of $|\phi|$ over $L\le|\xi|\le T$ and $0\le\arg\xi\le\pi/(2d)$. The Jacobian supplies the original factor $t$. In particular we can extend the integration region outwards.

Extract the coefficient of $U^aV^b$ in $G$ on complex circles of radii $r,s$. For $b=0$ set $s=0$ and use the univariate formula, with $s^0=1$. Cauchy's bound on the coefficient and the arithmetic-geometric mean inequality on the squared moduli of the $d$ factors give
$$ |\phi(\xi)|\le \frac{F(\xi)^{d/2}}{N_{a,b}r^a s^b}, $$
$$ F=1+2r|m_1|+2s|m_2|+r^2(1+m_2)/2+s^2(1+m_4)/2+rs|m_1+m_3|. $$
The mixed term follows from $2\cos u\cos(2u)=\cos u+\cos(3u)$. The bound applies at every choice of coefficient phases. It keeps the exact support constraint.

## Finite cover and certified errors

Use mesh width $1/N$. A column with left edge $i/N$ uses $\lceil(i+1)/p\rceil$ full cells from height zero. The slope bound $1/p\ge\tan(\pi/(2d))$ follows from $\pi<22/7$, $\sin x\le x$, and $\cos x\ge1-x^2/2$. The starting horizontal coordinate is at most $L\cos(\pi/(2d))$. Every cell uses all four corners.

The second derivative of $m_k$ in either coordinate has magnitude at most $k^2/2$, since the average squared direction coordinate is $1/2$. Apply one-dimensional interpolation in each direction in turn. The error is at most $k^2/(8N^2)$ in total. The interpolation operators have norm one and commute, so no mixed derivative is needed. Use convexity for the absolute values. An upper bound for $F$ in a cell equals its largest corner value plus
$$ \frac{2r+8s+2r^2+8s^2+10rs}{8N^2} $$
and an allowance for computing the corners. Raise that upper bound to the power $d/2$ only after these additions. Sum over the cells, multiply by $1/N^2$, and use $2d/\pi\le2d/3$. The primary calculation rounds that factor up to 43 or 86.

| Program | $d$ | $T$ | $L,n$ | $r,s$ | $p$ | Horizontal intervals and $N$ |
|---|---:|---:|---:|---:|---:|---|
| fourier.py | 64 | 5120 | 15/16, 62 | 3/2, 4/5 | 40 | [14/16,2] at 16, [2,5120] at 3 |
| fourier.py | 128 | 5120 | 2, 110 | 1/2, 0 | 80 | [3/2,5120] at 2 |
| crosscheck.py | 64 | 5376 | 1, 62 | 3/2, 4/5 | 39 | [15/16,2] at 16, [2,5376] at 4 |
| crosscheck.py | 128 | 5376 | 19/10, 106 | 1/2, 0 | 79 | [5/3,5376] at 3 |

For either program use the exact identity
$$ d\,m(x,y)=\cos x+\cos y+2\sum_{j=1}^{d/2-1}\cos(x\cos(j\pi/d))\cos(y\sin(j\pi/d)). $$
It pairs directions $j$ and $d-j$.

**Primary grid.** Work at scale $Q=2^{80}$. Repeated half-angle identities with integer square roots enclose the initial cosines to within $100/Q$. Evaluate $\cos(\cos(j\pi/d)/N)$ at the left endpoint through degree 26. The next term is below $1/Q$. Including truncation to an integer, the error is at most $102/Q$. In the recurrence $c_{k+1}=2c_1 c_k-c_{k-1}$ the computed values have magnitude at most two, checked at every step. Treat it as the recurrence with the true coefficient and additive errors at most $409/Q$. The response to a unit impulse after $j$ steps is $U_j(\cos t)=\sin((j+1)t)/\sin t$, bounded by $j+1$ including the endpoints. Thus the error up to step $K$ is at most $410K^2/Q<10^{-9}$. The product identity above gives error at most $3\cdot10^{-9}$ in each $m_k$. The code adds $10^{-6}$ at degree 64 and $10^{-7}$ at degree 128 to $F$, more than the resulting weighted errors. All final vertex roundings go upwards.

**Second grid.** Use scale $10^{30}$, Machin's identity with 30 terms per arctangent, and Taylor polynomials for sine and cosine through degrees 39 and 38 on $[0,1.6]$. Each omitted error is below one scale unit. The bound $1.6^{40}10^{30}<40!$ is checked. The angle error before the first Taylor evaluation is below two units. The error in either component of a step after the two evaluations is at most six units. Each rotation uses integer rounding with Euclidean error below two units. The computed complex points have norm below three by the coordinate checks. Comparing to exact unit rotations therefore adds at most 50 units per step, below $10^{-18}$ overall. The $10^{-11}$ allowance in $F$ suffices. The grid rounds upwards at scale $10^9$.

**Scope.** The two grids, frequency cutoffs, trigonometric routines, moment recurrences and integral calculations differ. Both use the same kernel and analytical inequalities. Agreement does not exclude a shared mathematical mistake. The concrete upper sums are in [results](results/).
