# Few nonzero rows and the case of identical digits

This is a second route from L3 to L4 that does not require the T3 outputs of different rows to be jointly uniform. Use the [earlier comparison on labels and fresh digits](argument.md). An upper bound on the number of active rows refers to whole nonzero S3 rows, not the number of independent directions in a dense source. Every case uses 512 independent position vectors **in the reference experiment**. A smaller set of occupied positions can be included by ignoring unused vectors.

## One or two rows with a common input

Assume each position has up to two nonzero entries, each an actual signed negacyclic shift of the same packed vector $\psi x_j$. There is no additive offset here. This is an equality on physical integer coefficients, stronger than an equality modulo 32. The signs and shifts can depend on the position and the earlier labels. There are at most two active rows overall. The one-row case requires only one such input. The zero witness also fits.

The [previous admission theorem](../joint/admission.md) applies automatically since each row contributes at most $224\cdot8^2=14336$ at one position. Even three active rows give at most 43,008 there. L3 exhaustion is below $2^{-4344}$ with that allowance. Use the weaker bound $2^{-237}$ in the common accounting.

### Low digits for every fixed tuple

Use one physical output coordinate and unwrapped integer $z=g\cdot x_j$. Before applying the packing transpose, the coefficients are the sum of at most two signed shifts of weight-31 masks, hence have magnitude at most two. After packing, all $|g_i|\le4$. Include zero inputs. At $u=9/1000$ bound $\mathbb E\exp(u\operatorname{bal}_{32}(z)^2)$ as follows.

* If some nonzero $g_i$ is even, its term is uniform on the subgroup of multiples of 2 or 4. Convolving such terms gives the uniform law on the subgroup of smallest step. Any odd term then gives uniformity on all residues by reduction modulo that step. With no offset there is no shift of an all-even subgroup.
* If every nonzero $g_i$ is odd, each magnitude is 1 or 3. When only one challenge occurs, pairing two occupied slots would give a nonzero even coefficient. Thus there are at least 31 odd entries in this case. With two challenges there are an even number of odd entries. The parity of the singleton count before packing is even whenever no double-odd pair is present, and each remaining occupied pair of odd parity gives two odd outputs. A pair of odds would force a nonzero even output. If just two odd entries survive, neither can have magnitude 3. Such a 3 must come from a pair with magnitudes 1 and 2, which also gives an odd entry of magnitude 1. This would leave just one odd physical slot before packing. A second slot of odd parity cannot disappear. The all-zero case contributes one.
* At least 12 odd entries give the uniform average times at most $1+16\rho^{12}$ by Fourier inversion. For 2, 4, 6, 8 and 10 entries enumerate the counts of magnitudes 1 and 3 and convolve the exact scalar laws. Negating a uniform digit on $[-8,7]$ translates it by one in law. Thus summing positive weights and scanning shifts from zero through their sum covers every choice of signs.

[The arithmetic](small.py) bounds the three nontrivial cases by 3.023881, 3.010963 and 2.957570 respectively. For a position the 128 weights sum to 224. Jensen bounds the exponential moment of the weighted energy divided by 224 by this same maximum, regardless of dependence of the coordinates. Multiply over 512 positions in the reference law. The event $U>17800000$ costs less than $2^{-214}$ before the density and selection factors.

### High digits without a test on the Gram matrix

Let $r\in\{1,2\}$ be the row bound. For fixed challenges write the weighted raw response as $Ax$ with the square roots of the output weights included. Each block is the product of a diagonal matrix of norm at most $\sqrt2$, convolution by a sum of at most $r$ masks of squared norm at most $31r^2$ and $\ell_1$ norm at most $31r$, and the packing of norm $\sqrt2$. Negacyclic convolution is a sum of signed permutation matrices and has 128 rows of the same norm. Consequently
$$
  \|A\|_F^2\le D=4\cdot512\cdot128\cdot31r^2,\qquad
  \|A\|_{\rm op}^2\le L=4\cdot31^2r^2.
$$
The input mean $\mu=-\tfrac12\mathbf1$ has squared norm 16,384. A centered base-16 digit is a sum of independent signs at scales $1/2,1,2,4$, so every linear functional of $x-\mu$ has exponential moment bounded by the centered Gaussian of covariance $(85/4)I$. This extends to the quadratic exponential moment of $\|A(x-\mu)\|^2$ by averaging $\exp(\sqrt{2t}\langle g,A(x-\mu)\rangle)$ over an independent standard Gaussian $g$ first or last.

For the Gaussian square, the eigenvalues before multiplying by $85/4$ sum to at most $D$, are bounded by $L$ and have sum of squares at most $DL$. The [log-moment inequality](../joint/argument.md) then gives, off probability at most $e^{-155}$,
$$
 \|Ax\|_2\le \sqrt{(85/4)(D+2\sqrt{155DL}+310L)}+\sqrt{16384L}.
$$
This is at most $\sqrt{626000000\,r^2}$ by the [integer square-root checks](small.py). The proof uses no assumption that a typical challenge has a small operator norm.

The actual high digits satisfy $32h=z-u_{\rm low}$, hence $H\le(\sqrt{W_z}+\sqrt U)^2/1024$. The one-row bound is 834,882 and the two-row bound is 2,875,037. The low and high exceptions each cost less than $2^{-180}$ in the ideal law after the density comparison, early and L3 selection, and the [tenth-moment transfer](bands.md). Indeed even the weaker $2^{-210}$ loses under one bit in density and early selection, then at most the factor 26 after transfer. The L3 histogram is automatic.

## Completing the energy calculation

By [Akita equation (66)](../refs/akita.pdf#page=42) a zero row has zero evaluation-trace partial and zero image. Each active partial costs at most $128(6\cdot256+4)\cdot7/4=344960$ after the seven-plane decomposition. Each entire T3 row costs at most eight times that deterministically. Alternatively use the [previous separate-output estimate](../extension/notes.md), $1120000r+3072h$ where $h$ is the sum of the missing dimensions on the separate affine fibers. This bound permits the entire T3 output of a row to repeat another row's output. Its exception costs at most $12\cdot2^{-219}$ before transfer, less than $2^{-192}$ after the early selection factor and transfer. This calculation involves only the input and images, so selection of a later nonce does not multiply its probability.

The [certified examples](bounds.json) use $C\le49152$. The last column includes every charge. Rows marked automatic for the raw bound use the argument above. On the remaining rows require the [off-diagonal Gram test](../joint/argument.md) on the source and supports, with right side equal to the raw allowance shown. The guarantee concerns that class only.

| Active rows at most | Fresh inputs and use at each position | Low budget | Raw squared budget | Allowed missing T3 dimensions | Total L4 energy bound |
|---:|---|---:|---:|---:|---:|
| 1 | One signed shift | 17,800,000 | 626,000,000 automatic | No T3 requirement | 21,788,674 |
| 2 | Same input used up to twice | 17,800,000 | 2,504,000,000 automatic | 160 | 24,145,629 |
| 2 | One unmixed anchor plus a fixed offset | 16,000,000 | 1,100,000,000 | No T3 requirement | 23,607,388 |
| 4 | One unmixed anchor plus fixed offsets | 16,000,000 | 1,100,000,000 | 300 | 24,179,548 |
| 5 | One unmixed anchor plus fixed offsets | 15,700,000 | 850,000,000 | 12 | 24,181,853 |
| 6 | One input used through six units | 12,500,000 | 1,100,000,000 | 480 | 24,128,922 |
| 7 | One input used through seven units | 12,500,000 | 1,100,000,000 | 24 | 24,193,050 |
| 8 | One input used through eight units | 11,000,000 | 1,100,000,000 | 40 | 24,191,517 |

The [band calculation](bands.md) gives ideal low-digit exponents 182, 174, 173, 175 and 171 respectively for the five combinations after the two automatic rows. The six-unit estimate uses the histogram factor 26. All other band examples here use the conservative 4,096 factor. Every total is below 24,200,000. The [same L4 retry calculation](bands.md) applies.

The cases use different assumptions about the relationship of the rows. Merely having at most eight active rows does not imply this result. In particular an earlier low-rank root need not have few nonzero rows later, and no proof that it supplies independent position vectors only by having duplicate rows is asserted.
