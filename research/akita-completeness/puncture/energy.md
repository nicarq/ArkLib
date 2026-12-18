# A polynomial test for the ten image energies

## Uniform projections suffice

Let $Y_{ij}$ be the 128 raw field coefficients in each of the ten T2 images of block 15. On a good local fiber, [every projection](argument.md#why-only-48-coefficients-per-row-matter) selecting at most 48 indices in **each row at once** is jointly uniform. Repeated occurrences in a monomial use the same field value.

Write $d_k(y)$ for the eight balanced radix-16 digits after choosing the [protocol representative](../law/prefix.hpp#L10), and put $w_j=1$ if $4\mid j$, otherwise $w_j=2$. The packing of two distinct inputs $a,b$ contributes $(a+b)^2+(b-a)^2=2a^2+2b^2$. Thus the packed squared norm of row $i$ and its centered score are
$$
 E_i=\sum_{j=0}^{127} w_j\sum_{k=0}^7 d_k(Y_{ij})^2,\qquad
 X_i=\frac{207}{65536}(E_i-38528).
$$
Here $38528=(256+2\cdot768)43/2$ is the **grid** mean. Each $X_i$ is a sum of 128 functions, each evaluated on just one word. Distribute the centering across those functions.

For any polynomial of degree at most 48 in each $X_i$ separately, its expectation agrees with that on 1,280 independent uniform **field words**. Expanding a monomial uses at most 48 word indices from each row. This applies even to a product of ten degree-48 polynomials. It would generally fail if individual rows alone were uniform. The [finite controls](verify.log) check a parity constraint and a duplicate-row example. [jointPower and polynomialTest](Puncture.lean) prove the expansion with the hypothesis that the difference of the two expectations vanishes on every permitted product. No degree restriction is imposed on a function of a single field word.

## A pointwise bound

Let $L=6\cdot10^{56}$ and define
$$
        P(x)=\sum_{j=0}^{48}\frac{x^j}{j!}+2048\frac{x^{48}}{48!}.
$$
It is nonnegative for all real $x$ and at least $e^x$ on $x\le72$. Indeed
$$
   (e^{-x}P(x))'=
       e^{-x}\frac{x^{47}}{48!}\big(2048\cdot48-2049x\big).
$$
The minimum on $(-\infty,72]$ occurs at zero or at 72. At zero the ratio is one. At 72 the added term alone exceeds $e^{72}$ by $e<2.7183$. Beyond 72 all terms are nonnegative. The coefficient 2,048 is chosen to cover the endpoint while adding little to the grid expectation.

If $\sum_i E_i>427000$, then $\sum_i X_i>131$. If every $X_i\le72$ then $\prod_i P(X_i)\ge e^{131}>L$. If some $X_i>72$, its 48th power covers the event. In all cases
$$
     \mathbf1_{\{\sum_i E_i>427000\}}
       \le L^{-1}\prod_i P(X_i)+\sum_i (X_i/72)^{48}.
$$
The right side is nonnegative and meets the separate degree limits. See [rowBound, rowNonneg, scaleThreshold and escape](Puncture.lean).

## Reference calculation

First apply the polynomial comparison to the independent-field model. Then embed that model in 1,280 independent eight-digit grids. Each injection omits 99 grid points. For a nonnegative function the density cost on the entire array is at most $(2^{32}/q)^{1280}<1001/1000$. This step takes place **after** the comparison, so we do not assume an independent grid law for a projected fiber.

In the grid let $a_j=\mathbb E[X_i^j]/j!$. These are the coefficients through degree 48 in
$$
  \prod_{w=1,2}\left(\frac1{16}\sum_{d=-8}^{7}
  \exp\left(\frac{207w}{65536}(d^2-43/2)z\right)\right)^{N_w},
       \qquad N_1=256,\quad N_2=768.
$$
[The integer convolution](energy.py) computes the moments of twice the centered energies before scaling. [A second calculation](verify.py) differentiates the formal logarithm and reconstructs the coefficients recursively. They agree exactly. The [checks](energy.log) give
$$
  \sum_{j=0}^{48}a_j+2048a_{48}<631,\qquad
  10\cdot48!a_{48}/72^{48}<2^{-104}.
$$
The grid rows are independent, so the total bound on a good observation fiber is at most
$$
      \frac{1001}{1000}\left(\frac{631^{10}}{6\cdot10^{56}}+2^{-104}\right)<2^{-95}.
$$
[certificate](Puncture.lean) checks the conclusion given monotonicity of the actual expectation, agreement on products, the two bounds on reference expectations after the density comparison, and the scaled implication for the event. The finite matrix and probability instantiations are separate.

## Individual coordinates

[Akita, Appendix K, equations (329)–(331)](https://eprint.iacr.org/2026/1983) separate the total packed norm from a local approximation involving cross moments. The distinction matters even on the good fibers here. Two different raw words in a packed pair are independent and uniform in the field, but their balanced digits have nonzero means.

Let $M=(2^{32}-1)/15$. The grid is the integer interval $[-8M,7M]$. The protocol representatives occupy $[7M-q+1,7M]$ and miss the first 99 grid entries. For plane $k$, put $v_{kj}=(\lfloor j/16^k\rfloor\bmod16)-8$ for $0\le j<99$. The exact digit mean and second moment are
$$
 \mu_k=\frac{-2^{31}-\sum_j v_{kj}}q,\qquad
 \nu_k=\frac{43\cdot2^{31}-\sum_j v_{kj}^2}q .
$$
For overlapping inputs $A,B$ from distinct words at this plane,
$$
 \mathbb E[(A+B)^2]=2\nu_k+2\mu_k^2,\qquad
 \mathbb E[(B-A)^2]=2\nu_k-2\mu_k^2.
$$
The [integer checks](verify.log) put these strictly between 43.499997 and 43.5, and between 42.499998 and 42.5 respectively. Using $2\nu_k$ for both would underestimate the plus coordinate. Their sum is exactly $4\nu_k$. These statements concern the specified ideal observation fibers before subsequent selection. They do not describe every selected transcript or the response distribution at L4.
