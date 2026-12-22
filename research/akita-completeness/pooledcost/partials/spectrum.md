# Linear balanced digits over the actual field

Use [the same period and grid calculation](../../frequencies/README.md#a-centered-digit-square) with $a(x)=\lfloor x/h\rfloor\bmod16$, $h=16^j$, $p=16h$. After the canonical translation, $l=a-8$ on the $q=2^{32}-99$ addresses starting at 99. The centered digit for this calculation is $a-15/2$. The absolute constant Fourier coefficient costs at most $99\cdot15/(2q)$, by considering the 99 omitted addresses of a complete collection of periods.

For a nonzero frequency take $t=k/q$, $z=\exp(2\pi i t)$. With $g=a$, compute
$$
 R(z)=(1-z^{99})\sum_{j=0}^{p-1}g(j)z^j
 -(1-z^p)\sum_{j=0}^{98}g(j)z^j .
$$
The magnitude is $|R(z)|/(2q|\sin(\pi pt)|)$. At $h=1,16$ use the [short polynomial calculation](../../frequencies/mass.cpp) in linear mode. Its degree, coefficient sum and curvature obey the same upper bounds as for the square calculation. For $h\ge256$ the second term vanishes. Writing $e(x)=\exp(2\pi i x)$ and summing the h copies of each digit gives
$$
 |R(z)|/2=T(t)Y(ht),\qquad
 T(t)=|\sin(99\pi t)/\sin(\pi t)|,\qquad
 Y(x)=\tfrac12\left|\sum_{i=1}^{15} e(ix)-15e(16x)\right|.
$$
In fact multiplying $\sum_{i=0}^{15}i e(ix)$ by $1-e(x)$ gives the displayed sum. These absolute values are invariant under reflection and translation by an integer.

The [endpoint calculation](linear.py) uses the [original integer sine table](../../frequencies/spectrum.py) at $N=2^{18}$ subdivisions and scale $2^{34}$. Each real and imaginary component of an exponential has error at most two table units. Thus an absolute error of $4\cdot30$ units covers the complex sum before division by two. The integer square root is incremented before adding this error. Divide by two and round up at scale $S=2^{14}$. Interpolation costs at most one further unit since
$$
 40 S\left(\sum_{i=1}^{15}i^2+15\cdot16^2\right)<8N^2.
$$
This uses the [chord estimate](../../frequencies/README.md#bounds-inside-each-grid-cell) for the complex polynomial before taking its magnitude. The triangle bound of 15 always applies. All other grid steps and the integer reciprocal summation are unchanged.

Let $m_j$ be the [eight upper bounds](linear.log) in thousandths for the centered digits. Each plane occurs 512 times. After the normalization $x=(2l+1)/\sqrt{85}$ the mean square of the Fourier norms is at most
$$
 R=\left\lceil\frac{4}{8\cdot85}\sum_j (m_j/1000)^2\right\rceil=1507.
$$
The original square-mode calculation is an independent replay target. Neither mode estimates Fourier mass by sampling.
