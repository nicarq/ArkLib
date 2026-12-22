# A pointwise upper bound on a digit square

Let $M=2^{32}$ and $q=M-99$. For one uniform field word use addresses $0\le x<q$ and $z=x+99$ by the [canonical translation](../../frequencies/README.md#a-centered-digit-square). For digit level j put $h=16^j$, $p=16h$ and
$$
             f(z)=((\lfloor z/h\rfloor\bmod 16)-8)^2-21.5 .
$$
We construct an upper function $G(x)$ in $[-21.5,42.5]$ and bound its Fourier norm on the q-element group. The norm throughout is the sum of absolute values of the normalized transform. Each application concerns one level only.

## The top six levels

For $h\ge256$ take $N=512$ and $H=p/N=h/32$. At vertex j modulo N set the value to
$$
 d_j=\max_{(j-1)H-50\le t\le(j+1)H+50} f(t)
$$
with t integral and f periodic. Interpolate linearly on this periodic mesh. Evaluate at $z'=(x+49)M/q$. Since $|z'-z|\le50$, both bounding vertices dominate $f(z)$. The resulting G is the interpolated value. As x runs over the field, $z'/p$ modulo one runs through the uniform grid with denominator q, because $M/p$ is a power of two. This gives the exact one-word moments by summing on each linear piece.

The norm is at most the discrete Fourier norm of the N vertex values. To see this interpolate the vertex character $c_j=\exp(2\pi i k j/N)$ at $t/q$ on the unit circle. For uniform integer $0\le y<Nq$ this interpolation is
$$
             \mathbb E_y c_{\lfloor(y+Nt)/q\rfloor}
                          \overline{c_{\lfloor y/q\rfloor}} .
$$
Indeed the remainder of y modulo q interpolates between the two adjacent indices. This is an autocorrelation at shifts Nt on the cyclic group of order Nq. Expanding the function of y into characters gives a sum of characters of t with nonnegative weights equal to squared Fourier magnitudes. The weights sum to one at $t=0$. Thus the norm for one interpolated character equals one. Expand the vertex array and use the triangle inequality. The permutation and translation in $z'/p$ preserve this norm.

## The bottom two levels

For $h=1,16$ take $D=M/128$ and let W be the ordinary convolution of the indicators of $[0,D)$ and $[0,q-D)$ divided by D. It has values $(x+1)/D$ on $[0,D)$, one on $[D,q-D)$ and $(q-1-x)/D$ on $[q-D,q)$. Put
$$
                 G(x)=42.5(1-W(x))+W(x)f(x+99).
$$
The norm of $1-W$ is one. On the circle it is a translate of a convolution of the two identical length-D indicators divided by D. Taking absolute values in frequency gives the normalized autocorrelation spectrum, whose mass is one.

Expand f on its period p. For a frequency j on this period write $r=jq/p$ and $\delta=r-\lfloor r\rfloor$. In the q-point transform of $W(x)\exp(2\pi i rx/q)$ consider the integer frequency $\lfloor r\rfloor+n$. With $d=|\delta-n|$ its absolute normalized coefficient is at most one. For $d>0$ it is
$$
 \frac{|\sin(\pi Dd/q)\sin(\pi(q-D)d/q)|}
      {q D\sin^2(\pi d/q)} .
$$
Here the product of the geometric sums is valid even for fractional r because the original convolution does not wrap. Choose q consecutive n giving distances at most $q/2$.

For $|n|\le1024$ use $\sin(\pi d/q)\ge3.14d/q$ by the first two sine terms. In the numerator replace $D/q$ by $1/128$ and $(q-D)/q$ by $127/128$, adding $10^{-6}$ to each absolute sine bound. This suffices since $\pi\cdot1025\cdot99/(128q)<10^{-6}$. The arguments after replacement are multiples of $\pi/32768$. Use $q/D<128$ for the quotient. Outside that range use $\sin(\pi d/q)\ge2d/q$ and bound the two tails by
$$
 \frac{q}{2D}\sum_{n>1024}\frac1{(n-1)^2}<\frac{64}{1023}.
$$
Multiply these norm bounds by the respective p-periodic coefficient magnitudes and add 42.5. In computing the moments directly, split each of the three intervals at fixed residue of $x+99$ modulo p. On each such progression G is affine in its index.

## Exact arithmetic and the physical half

[soft_planes.py](soft_planes.py) uses twice the centered values at the mesh points and on the two short periods. For Fourier entries it brackets $\pi$ by [the Machin calculation](../../frequencies/README.md#bounds-inside-each-grid-cell) and evaluates the degree-19 sine polynomial on the first quadrant using integer arithmetic. At scale $10^{10}$ the truncation and angle errors total less than half a unit. After flooring, reflection and sign, two units suffice per sine or cosine. Add the absolute component errors before taking the integer square root plus one. The angular bounds, norm estimates and sampling sums are recomputed from the formulas.

For the [two halves](../centered/pricing.md#the-two-fourier-estimates) let $w_i$ be one on multiples of four and two elsewhere. A doubled half has centered and scaled upper energy
$$
             X=\frac{2}{400}\sum_{i=0}^{63} w_i G(x_i) .
$$
The corresponding energy $4816+400X$ is at least the physical doubled half energy and stays in $[0,14336]$. The norm bound is $224\|\widehat G\|_1/400$ by the triangle inequality. The constant term of each power of X is the corresponding moment on **independent uniform field words**. For single-word powers through four sum on each affine progression using the telescoping differences of successive integer powers. Use binomial convolution to combine 16 copies of weights $(1,2,2,2)$, then scale the result. The [moment table](soft_planes.log) reports outward-rounded values. The computation of the price uses the exact rational moments and upward norm bounds. Independence is used for the constant coefficient only.
