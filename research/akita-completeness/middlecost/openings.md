# A signed rank-one example with all openings included

Use the actual selected-law response $D$ of residualrank/response.md, the corrected 73,231-byte one-group direct fp32 schedule, uniform shared setup entries, fresh independent labels, and the earlier first-success comparison. The fixed input below has a comparison with **only the high digit energy left on a prospective proposal**. It retains a prefix expectation. No claim about the total honest rejection probability follows from the fee alone.

## Exact input

Write $X$ for the root ring indeterminate and $q=2^{32}-99,\ F=\mathbb F_q,\ K=\mathbb F_{q^4}$. Keep the signs $\sigma_i$ and the 60 active positions $c_r=43r+1$, $0\le r<60$, of signed.md. Explicitly $\sigma_i=1$ when $(i^3+i)\bmod1031<516$, and $-1$ otherwise. Use the all-zero ordinary query. In row $i$ and column $c_r$ use the root digit polynomial
$$
 M_{i,c_r}=\sigma_i V_r,\qquad
 V_r=\sum_{\ell=0}^3 X^{32((4r+\ell)\bmod64)+\ell}.
$$
All other entries vanish. This is a **second** signed input. The constant entries of signed.md do not give the shift argument below. The four exponents are distinct and below 2048. In each group of five radix-128 digits at most one is active, with coefficients $0,\pm1$, so even position four gives magnitude at most $128^4<q/2$. The root is fixed before any setup or mask.

The T0 images have form $\sigma_i U$ with $U$ uniform. Every $V_r$ is a short unit by the two-factor test of carry/argument.md. Thus position 2538 repairs the first 256 setup entries as before. In the packing and partial formula of refs/akita.txt (56)–(57), the zero query reads only the first group and the lane with exponent zero modulo 32. In $V_0$ only exponent zero contributes. The first partial E0 is $128\sigma_i$ at scalar zero and zero elsewhere, exactly as in signed.md.

Write $Z$ for the common signed sum of L0 challenge polynomials of length 64 before the stride-32 embedding. The response at $c_r$ is $V_r Z(X^{32})$. Each lane $\ell=0,1,2,3$ therefore contains one signed negacyclic shift of $Z$, with no additions between lanes. The first nonzero balanced radix-eight plane is common to all the active columns, since its index is the minimum divisibility by eight among nonzero coefficients and is invariant under sign changes and permutations. The raw joint exception of a pass and $Z=0$ is still at most $2^{-128}$. On a pass $Z\ne0$ is a unit in $F[T]/(T^{64}+1)$. Indeed $q$ has order 32 modulo 128. The two degree-32 factors are $T^{32}\pm\sqrt{-1}$. A zero component would imply $Z_k^2+Z_{k+32}^2=0\bmod q$ for every $k<32$. This forces all coefficients to vanish because $|Z_k|\le 2048$.

Thus the triangular pivots, the 49-row extension, the $2^{-100}$ selected exception, and the 13-block low and middle comparison of signed.md still hold. In particular all 109 T1 products have the same joint law on the repair fiber. None of this conditions on opening success.

## Why a raw E1 rank suffices in blocks 12–14

Use the extension coordinates of moving/points.hpp, functions nextPartials and tracePartials. For a length-128 vector let $P$ be the packing of law/prefix.hpp. In the notation of pointcost/projected_slots.md, lines on compression of the four directions, this is an invertible $F$-linear map to $K^{32}$. Coordinate $j=0,\ldots,31$ is the element of $K$ with basis entries at logical indices $4j,\ldots,4j+3$. The basis $e_0=1,e_1,e_2,e_3$ is realized by $e_i=Y^i+Y^{-i}$ for $i>0,\ Y^8=-1$. Multiplication by all four directions spans the physical 128 coordinates if the original vectors span $K^{32}$ over $K$.

Each of the three blocks contains 32 entire S1 rows of E1 partials, with four length-128 basis arrays per row and eight digit planes per array. If $u,v$ are any two raw basis arrays in the block, then $P(u-v)=\sum_{d=0}^7 16^d(P(u_d)-P(v_d))$ over $F$. This uses their actual balanced digits, even at representatives adjusted by $q$. Consequently full $K$-affine span of the raw packed basis arrays implies the required rank of the actual difference matrix. This order of operations avoids treating digit extraction as polynomial.

The twelve E1 coordinates are the four lane and eight position coordinates of the fresh outgoing point. Use their 48 independent uniform base-field components as variables. Each raw packed entry is a polynomial over $K$ of total degree at most twelve, because multiplication of extension coordinates is bilinear over $F$. Given earlier inputs to these rows, any point witnessing full affine span supplies a nonzero 32-row minor of differences over $K$ of degree at most 384. Its probability of vanishing on the actual point is at most $384/q$, by polynomial zero counting over the subset $F\subset K$. The witness may differ by block. A union bound suffices for the one common E1 point. Earlier restrictions on unrelated draws are removed before this comparison.

### Blocks 12 and 13

For a lane coordinate choose its odds $\rho/(1-\rho)$ to be $e_1,e_2,0,0$ in increasing bit order. These values are allowed because none is $-1$. The four nonzero lane weights are a common nonzero factor times $1,e_1,e_2,e_1e_2$. They form a basis over $F$ since $e_1e_2=e_1+e_3$. Thus the four raw E1 basis arrays are an invertible common linear combination of the four lane arrays.

Choose position odds $8^{2^j}$, $0\le j<8$, all different from $-1$. The weight of position $k$ is then a common nonzero factor times $8^k$. Since S1 row $r<60$ contains the six digit planes starting at $6+2r$, the weighted sum exactly recombines the integer response, times $8^{6+2r}$ and the common factor. This step uses the actual radix eight, including carries. In a lane $\ell$ the length-128 reading has zeros on odd positions and the shift of $Z$ by $(4r+\ell)\bmod64$ on even positions.

Use rows 0 through 15 in block 12 and 32 through 47 in block 13. Each set yields all 64 shifts, a basis of the even-support space by invertibility of $Z$. The first row in either set also occurs sixteen rows later, with its arrays scaled by $8^{32}=970299\bmod q\ne1$. Subtracting the two copies puts each of the first row's arrays in the span of differences. Now every array lies in that span. Even-support vectors include the 32 logical singleton positions $4j$, one for each coordinate of $K^{32}$. This witnesses full $K$-affine span in both blocks.

### Block 14

Take the same lane odds and select position zero by Boolean coordinates. In order of the eleven T0 slots, use S1 rows
$$
 93,75,79,72,87,69,95,88,81,74,89 .
$$
They all read the same image $-U$ in column zero. In fact $256r-16768=11i+u$ has $\sigma_i=-1$ and $u=0,\ldots,10$ in the stated order. Thus the 44 underlying lane arrays are
$$
 R_{u,\ell}[d]=\mathrm{digits}(-U)[2048u+16d+\ell],
 \quad 0\le u<11,\quad 0\le\ell<4,\quad 0\le d<128
$$
using the width-256, eleven-plane radix-eight representation. The four actual arrays in each row are the invertible combination above. Packing, taking those combinations and differencing against the first array therefore give a $43\times32$ matrix over $K$ obtained from the 44 packed lane arrays by a fixed left map of rank 43.

If this matrix fails to have column rank 32, some column is in the span of the other 31. Fix one such target in the test. Its 176 logical digits are distinct and use 128 native words. Indeed for logical position $4k+s,\ 0\le s<4$, split $2048u+16(4k+s)+\ell$ into a quotient and remainder modulo 256. Dividing the quotient by eleven gives the native group and the digit number. project.py also checks that none of the other columns uses a target digit, even though native words can coincide.

On just those 128 uniform words enlarge the canonical strings to the independent grid with lower ten digits in $[-4,3]$ and last digit in $[-2,2]$. The last range follows from the centered representative and the two endpoints of the lower digits. The density charge is at most $(5\cdot8^{10}/q)^{128}$. Freeze all nontarget digits on this grid. The 44 target entries are then independent elements of $K$, with every atom at most $5^{-4}$ by the four basis coordinates. The preimage of a subspace of dimension at most 31 under the rank-43 map has codimension at least twelve. Exposing free coordinates determines twelve pivots. The common-witness failure for this block costs at most
$$
 32(5\cdot8^{10}/q)^{128}5^{-48}<2^{-64}.
$$
This is a marginal bound on the setup before early selection. It did not require the event that the 109 products have full rank, nor a second setup.

## Charging all 240 openings

For blocks 0–11 use the top-free-slot bound of pointcost/projected_slots.md. All 1,024 root rows are active. Its selected union costs at most $1.72\cdot10^{-15}$. For blocks 15–29 use the live-half affine-span argument of shifts/argument.md on the good rank branch of signed.md. Rows 0 through 108 are live there, including the required half of row 108. The half-span failure is less than $2^{-451}$ per half. The following larger combined bound is convenient:
$$
 e=1.72\cdot10^{-15}+\frac{251}{250}
 \left[32(5\cdot8^{10}/q)^{128}5^{-48}+\frac{3\cdot384}{q}+218\cdot2^{-289}\right].
$$
It is below $270\cdot10^{-9}$. The additional response fee $\lceil 10^9(5\gamma S/g)e\rceil$ is **3,363 ppb**. The separate $2^{-100}$ rank and early exception has already been included in the middle fees. In applying the conditional opening moments of shortspan/openings.md, the rank event is determined before the prospective E2 point, and the 224 binary cap is taken first.

## Exactly what remains

For every reached L2 prefix use the original $s_j,W_j,V,x,t,\gamma,g,S,\alpha,\beta_0$ of residualrank/response.md and middle.md. In band $i$ use $c_i$ of middle.md. Write $o=1_{j<240}$, $v_i=37856+9520o$ and
$$
 \lambda_i=\max_{1\le v\le v_i}\frac{w_i(v+224+\Delta)}{\beta_0 v^4}.
$$
These are the slopes already paid by book.py. Use one raw set of 30 L2 masks, with all repeated reads preserved. For each high-channel raw scalar $z$ take
$$
 d_H(z)=\min(7,\max(-8,\lfloor (z+136)/256\rfloor)).
$$
This is the actual top digit on a pass, since the combined lower two digits lie in $[-136,119]$. It gives an extension on failures. Let $H_j$ be the weighted sum of its squares on the pair $171(j-2)\bmod512$ and its partner 512 higher. Define
$$
 A_j(h)=\max_{0\le v\le v_i,\ v\in\mathbb Z}
  \{C(s_j+c_i+224+h+v)-W_j\beta_0\lambda_i v^4\}.
$$
At $\alpha V\le tS$ put $P_H=\min(S-\alpha V,(\sum_j A_j(H_j)-\alpha V)_+)$, and put it at zero otherwise. It is safe to omit all L2 proposal stops here, since the new expression is nonnegative. Define
$$
 D_H=\begin{cases}
 0 & x\ge .99,\\
 \gamma(\mathbb E_m P_H-(1-\theta)\beta_0V)_+/(g(1-x)) & x\le .8,\\
 5\gamma(\mathbb E_m P_H-(1-\theta)\beta_0V)_+/g & \text{otherwise}.
 \end{cases}
$$
Here $\mathbb E_m$ averages the raw masks at this prefix. There is no remaining E2 point or low or middle response in the formula. The outer expectation still uses the original selected prefix, including its shared setup and T2 image values.

Indeed, on a pass put $v=(T_j)_+$ from middle.md with both pairs and every present opening removed. Monotonicity covers negative $T_j$ by zero. The error of using $A_j$ is at most $W_j\beta_0\lambda_i (Y+O)^4$, precisely the moment charge used in the proof there. This justifies the larger quartic subtraction directly on the raw draw. On good prefixes the proof of middle.md now goes through unchanged. Drop the good indicator on the nonnegative $D_H$ and charge the exceptional prefixes as above. Thus
$$
 \boxed{\mathbb E[1_{R_2}D]\ \le\ \mathbb E[1_{R_2}D_H]+\delta\cdot10^{-9}.}
$$

| Guard $\Delta$ | Credit share $\theta$ | Joint fee | Projection fee | Total $\delta$ in ppb |
|---:|---:|---:|---:|---:|
| 600 | .8 | 39 | 3,363 | 3,402 |
| 800 | .8 | 1,243 | 3,363 | 4,606 |
| 900 | .8 | 9,117 | 3,363 | 12,480 |
| 1000 | .9 | 14,847 | 3,363 | 18,210 |
| 1100 | 1 | 32,559 | 3,363 | 35,922 |

For another sufficient test define
$$
 \Omega_i(h)=\max_{0\le v\le v_i}
 \big(w_i(224+h+v)-\beta_0\lambda_i v^4\big)_+
$$
over integer $v$. This uses the same definition of $w_i$ extended through all required energies. In particular $\Omega_i(h)=0$ for $h\le\Delta$. The image guide gives $A_j(h)-\alpha W_j\le W_j\Omega_i(h)$, so the looser image-free upper bound is
$$
 D_H\le\frac{5\gamma}{g}
 \min\left(S,\sum_j m_i p_i(14336)
        (\mathbb E_m\Omega_i(H_j)-(1-\theta)\beta_0)_+\right).
$$
In the sum $i$ is the band of $j$. The last expectation still depends on the actual packed S2 inputs. The [joint response bound](../jointcost/README.md) uses a different estimate of D that includes high digits. For instance the guard-800 line needs at most 95,568 ppb for $\mathbb E[1_{R_2}D_H]$ and the two other unresolved costs combined under interiors/price.md.
