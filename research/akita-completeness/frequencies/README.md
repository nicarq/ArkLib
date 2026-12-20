# Fourier cost of the twelve-word test

The [unsplit comparison polynomial](../general/README.md#reducing-the-degree-of-the-test) with the [pooled constants](../residualrank/response.md) has normalized Fourier mass below $2^{75}$ for every residual position and allowed band. This includes the constant term. Even after multiplying the 36 window weights by ten possible physical rows and the early selection factor $1.003291$, the **weighted sum** of these masses is below $2^{75}$. A mean absolute bias of $2^{-100}$ per nonconstant character therefore costs at most 25 parts per billion in the window calculation, using the unrounded sum.

## A centered digit square

Let $Q=2^{32}$, $q=Q-99$, $h=16^j$ for $0\le j<8$, and $p=16h$. For $a(x)=\lfloor x/h\rfloor\bmod16$ take
$$
 f(x)=(a(x)-8)^2-43/2,\qquad 99\le x<Q.
$$
The [canonical interval](../excess/argument.md#the-digit-spectrum) differs from this address convention by translation, which preserves Fourier magnitudes. The mean of this function on the full $Q$ addresses is zero. Thus the absolute mean on these $q$ addresses is at most $99(85/2)/q$.

For $1\le k\le(q-1)/2$ put $t=k/q$ and $z=\exp(2\pi i t)$. Subtract the constant $85/2$ to use $g(x)=a(x)(a(x)-16)$. This leaves every nonzero Fourier coefficient unchanged. Summing the complete periods up to $Q$ gives
$$
 (1-z^p)\sum_{x=99}^{Q-1}g(x)z^x=
 (1-z^{99})\sum_{x=0}^{p-1}g(x)z^x
 -(1-z^p)\sum_{x=0}^{98}g(x)z^x=:R(z).
$$
Here $z^Q=z^{99}$ and $z^p\ne1$. The normalized magnitude is $|R(z)|/(2q|\sin(\pi pt)|)$. Both signs have the same magnitude.

For $h=1,16$ evaluate $R$ directly as the polynomial displayed above. For $h\ge256$ the last 99 terms subtracted are zero. Each digit value repeats $h$ times. After summing the geometric series, $|R(z)|/2$ is exactly $T(t)Y(ht)$, where
$$
 T(t)=\left|\sum_{b=-49}^{49}\exp(2\pi i b t)\right|
     =\frac{|\sin(99\pi t)|}{|\sin(\pi t)|},\qquad
 Y(u)=\left|\sum_{b=1,3,\ldots,15}b\sin(\pi b u)\right|.
$$
For the second identity center the digit sum at 8. The absolute value of the geometric sum contains $|\sin(\pi u)|$. Multiplying $64+2\sum_{l=1}^7(64-l^2)\cos(2\pi l u)$ by $\sin(\pi u)$ gives the signed odd sum by telescoping. Both magnitudes are periodic and invariant under reflection.

## Bounds inside each grid cell

Use $N=2^{18}$ cells on the circle, folding the input to $[0,1/2]$. For a sum of harmonics with terms $c_j\exp(i b_j x)$ the magnitude on a cell is at most the larger of the two endpoint magnitudes plus
$$
 \frac1{4N^2}\sum_j |c_j| b_j^2,\qquad |b_j|/N\le1 .
$$
Indeed write the two endpoints as shifts $-s/N,(1-s)/N$ from the current point. With weights $1-s,s$ the linear terms cancel. The bound $|\exp(w)-1-w|\le|w|^2$ for $|w|\le1$ and $s(1-s)\le1/4$ give the result. [Chord.lean](Chord.lean) proves this estimate for the list of complex increments. The largest polynomial index in use is 354, so all the increments satisfy the size restriction.

[The tables](spectrum.py) use $B=2^{34}$ for sine. Machin's identity and the alternating series for arctangent bracket $\pi$ between the consecutive multiples of $10^{-18}$ used there. With the lower endpoint and an angle in the first quadrant, take the degree-19 lower Taylor polynomial and round down. The input error and degree-21 remainder sum to less than $1/B$, so the stored value differs by at most $2/B$ including rounding. Reflect to get all other angles. Positive arguments on the first quadrant have a checked positive lower bound.

* For $T$ take the upper sine magnitude divided by the lower denominator at each endpoint, using 99 at zero. For $Y$ add $2\sum_{b=1,3,\ldots,15}b=128$ in table units to its absolute numerator. Use scale $2^{14}$ for the two tables. The interpolation errors are less than one unit each, by the two squared-frequency checks in the script and $\pi^2<10$. Cap by 99 and 64 respectively.
* In the two short polynomials $R=\sum a_j z^j$ the error at a grid point is at most $4\sum |a_j|$ in sine units. A complex norm is rounded up by an integer square root check. Add $10B\sum j^2|a_j|/N^2$ rounded up for interpolation. To bound $|R|/2$ on the common scale $2^{28}$ divide by $128$ rounding up.
* Put $r=\min(pk\bmod q,(-pk)\bmod q)$. Then $1\le r\le(q-1)/2$. The remaining factor is $X(r/q)/r$ where $X(x)=x/\sin(\pi x)$. Concavity of sine on the first quadrant makes $X$ increasing. Use the right endpoint and the sine lower bound to round up $X$ at scale $2^{18}$.

[The counter](mass.cpp) sums each bound after division by $r$ rounded up at scale $2^{46}$. It covers every positive frequency in the indicated range once. All table indices use integer division. The polynomial coefficient mass is at most $2\cdot64(256+99)$, so each scaled component fits in 51 bits. Squaring and the curvature product use 128-bit arithmetic. The numerator at scale $2^{28}$ is below $2^{45}$ and the reciprocal entry below $2^{18}$. Adding $r-1$ for ceiling division fits in 64 bits. The frequency sums use 128 bits. [The log](spectrum.log) lists each positive-frequency sum, then the full mass upper bounds in thousandths including both signs and the mean.

## Cost of one residual placement

Let $m_j$ be these full mass bounds in ordinary units. The norm of each centered plane is at most $X_j=224m_j/400$. For a polynomial $P$ write $P^+$ for its polynomial with absolute coefficients. With $a,b,J,k,\lambda,L,H$ from the [comparison](../general/README.md#reducing-the-degree-of-the-test), set
$$
 v=\lambda\sum_j a^+(X_j),\quad u=\lambda\sum_j b^+(X_j),\quad
 e=\lambda k\sum_j (J^2)^+(X_j).
$$
Submultiplicativity by convolution gives $L^+(v)+H^+(u)+7e$ as an upper bound. [The price calculation](prices.py) takes the maximum over the allowed bands at each position. [The results](prices.log) use all 160 residual positions and the original weights. The weighted total with the ten-row choice uses just the 36 positions in blocks 23 through 28. No proposal, retry or setup entry changes.

Run `bash frequencies/check.sh` from the research directory with Lean 4.36.0, NumPy and a C++17 compiler supporting unsigned 128-bit integers. [The independent controls](controls.log) use floating point to challenge the grid envelopes, exact integers to compare coefficient identities against complete digit arrays, and frequencies near poles. The upper bounds themselves use integer and rational arithmetic. [The axiom check](axioms.log) covers the interpolation lemma. The Fourier identities and the transfer to the price polynomial are written proofs.
