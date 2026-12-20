# One high quadratic and the two lower planes

Use the [four-shift fixed root and zero query](../middlecost/openings.md#exact-input) and the ideal honest law. At a reached L2 prefix, all expectations with subscript m use the one prospective mask set and its fresh point before rejection. This note bounds the actual response comparison on that law. Keep the early rank condition of that example and the [four-coordinate test](normals.md). The only extra exceptional event here is the parity test below. Denote the good reached prefixes by G.

Fix one physical column j. Use the displacements $r_d=171(j-d)\bmod512$ for $d=0,1,2$. Each plane uses the two channels $r_d,r_d+512$, and each channel uses one cell from each of thirty blocks. Write L, M, H for the actual low, carried middle and high pair energies on a pass. O is the actual opening energy minus 4816 for $j<240$ and zero otherwise. First bound the binary contribution by 224 in columns 80 through 271 as in [the shared point calculation](../pointcost/all_openings.md). After that bound O is independent of the raw masks, conditional on the prefix.

### Two sets of masks

The **new** set consists of blocks 16 through 28. The **old** set consists of the other seventeen. These names refer to the split of one raw draw. At a fixed prefix the two sets of masks are independent of each other. All planes and columns reuse them. The packed **inputs** to the two sets may have arbitrary dependence.

For the low and middle pairs extend the [residue expressions](../middlecost/middle.md#expanding-the-carried-digit-without-a-frequency-cutoff) to all draws. With Y the sum of their parity-centered functions there and $p_i$ the parity at a low site i, put
$$
          J=224-\sum_{i\ {\rm low}}w_i p_i
             =\tfrac12\sum_{i\ {\rm low}} w_i(-1)^{p_i}.
$$
Exactly $L+M-19264=Y+J$ on passes. This identity uses the low carry, all 256 low coordinates and their weights.

## Restoring the parity savings

At a fixed prefix square the bias of a binary character of the low output using two independent support indices in the algebraic expansion. Only the new blocks are needed. Old supports contribute a factor of modulus at most one. The $4$-th power of J uses characters of weight at most four on the two channels combined. Under independent fair parities its constant term is
$$
       \frac{3\cdot832^2-2(64+192\cdot16)}{16}=129400.
$$
For a nonconstant term choose a channel with a nonzero label. Its order $\nu$ at $1+X$ in the binary cyclic ring is at most 96 by [the binary recurrence](../lowcost/low_charge.md). Equivalently, if $\nu\ge97$ the word consists of four equal quarters with each quarter of even weight. A nonzero such word has weight at least eight.

At each new block use the [packing projection](../lowcost/binary_low.py) at dimension $128-\nu\ge32$. Its rank is at least sixteen. On the independent digit grid, orthogonality in just the chosen channel forces the support difference into the kernel of this map. The two channels use disjoint input words, so a nonzero label in the second channel can only add constraints. The exact colex collision estimate there is at most $\delta=0.0021$ for every such rank. On the comparison fiber of [the signed example](../middlecost/signed.md) all 26 low cells come from disjoint word sets. Thus the unnormalized reached second moment of the conditional bias restricted to the good rank branch is at most $\tau\delta^{13}$ with $\tau=201/200$. This includes selection and digit density. Drop all other restrictions on the nonnegative squared modulus **before** using orthogonality.

The coefficient mass in the expansion of $J^4$ is $224^4$. The triangle inequality in the prefix second norm and Markov's inequality show that, except for total selected mass at most
$$
  512\tau\,224^8\delta^{13}/(19^4-129400)^2 < 2^{-60},
$$
every column has $\|J\|_{4,m}\le19$. The computation in [pair.py](pair.py) uses the exact maximum collision bound in place of $\delta$.

## Split the centered high quadratic by edges

For the 34 old and 26 new high cells write $U_o,U_n$ for their total energies and $R_o$ for the old spectral norm of [the high comparison](../highcost/high.md#the-high-center-and-its-conditional-fourth-moment). For odd 256th roots z put
$$
             Z_n=\max_z\sum_{\text{new high }x}|x(z)|^2.
$$
With $\kappa=171/10^6$ and $\xi=1465/10^6$ define the prefix quantities
$$
 a=\kappa R_o,\qquad b=\kappa\sqrt{(2U_o+U_n)Z_n},
 \qquad h=296+\xi(U_o+U_n).
$$
In the high digit bound $H\le h+A+B$, A is the centered raw sign quadratic scaled by $3/126976$ restricted to unordered edges with both vertices old. B uses every other edge, including each mixed edge. Each part has zero mean over the masks. The [edge proof](../powers/argument.md#the-raw-quadratic-form) applies with any omitted edges set to zero. In particular
$$
 \|A\|_{2,m}\le a,\qquad\|A\|_{4,m}\le2a,\qquad\|B\|_{4,m}\le2b .
$$
The old estimate uses the trace bound $416R_o^2$. To verify the last inequality let $C_o,C_n$ be the two column submatrices of all rotations onto the pair of 128-site outputs. Let W be the diagonal of output weights. After unitary negacyclic Fourier transformation every two-channel Gram block of $C_n C_n^*$ has trace at most $Z_n$. Thus $C_n C_n^*\le Z_n I$. Summing over the full rotations gives
$$
 \|C_o^* W C_n\|_F^2 \le Z_n\operatorname{tr}(C_o^* W^2 C_o)
                       =416 Z_n U_o
$$
and the same inequality with $C_o$ replaced by $C_n$. Both off-diagonal rectangles and the new square cost at most $416(2U_o+U_n)Z_n$ together. This is the trace majorant for B in the edge proof. The constants satisfy $3\sqrt{416/8}/126976\le\kappa$. Neither the trace nor the fourth moment uses a draw conditional on a pass.

## Averaging over the new masks first

For $r=1,2,3,4$ the [middle and low expansion](../middlecost/middle.md#recombining-moments-and-prices) gives nonnegative prefix variables $F_r$ with
$$
   |\mathbb E_{\rm new}Y^r|\le F_r
$$
for **every** choice of the old masks. Indeed at each fixed support use the larger parity envelope. The old contribution to a character of the integer sum is a phase of modulus one. Taking absolute values after averaging the new signs and then averaging the new supports gives exactly the selected-block kernel of that argument. No phase or parity constraint from the old masks is used. The input to this estimate consists of the 52 disjoint half cells at the two lower planes. Each location uses thirteen new blocks with one comparison group.

Write $K_{m,r}(t)$ for the nonnegative coefficients there with m distinct nonconstant sites and prefix norm order t. The constant term is independent of t. The restriction to $2\le t\le10$ in the earlier table is only a search range. The same Hölder proof works at every integer $t\ge2$. On any prefix event of mass p the conditional second norm of $1_G F_r$ is at most
$$
    f_r(p)=K_{0,r}+\sum_{m=1}^r
       \min_{t\in T,\ mt\le64}
               (\tau/p)^{1/t}K_{m,r}(t),
 \qquad
 T=\{2,\ldots,10,12,14,16,18,20,24,28,32,40,48,64\}.
$$
Apply the larger conditional t-norm to each m separately before the triangle inequality. The arithmetic controls for the exponentials cover every used kernel load.

### The combined norm at a reached event

Let $d_j(p)$ be an upper bound for $(\mathbb E[1_G a^{2j}\mid E])^{1/2}$ for every prefix event E of mass p, $1\le j\le3$. Use $b_p$ for an upper bound on $\mathbb E[1_G b\mid E]$. These and the bound on h are supplied in [the energy calculation](energy.md).

Inside G expand $Y+A$ conditional on the old masks. For A use its norm bounds, including $\mathbb E_m|A|^3\le4a^3$. Average over E with the indicator of G and use Cauchy between each $F_r$ and the corresponding power of a. The following bounds hold for the magnitude of the signed mean and for the second and fourth moments. We write v and f for the latter two upper bounds.
$$
\begin{aligned}
 |\mathbb E[1_G\,\mathbb E_m(Y+A)\mid E]| &\le f_1,\\
 v&= f_2+2 f_1 d_1+d_2,\\
 f&= f_4+4f_3 d_1+6f_2 d_2+16f_1 d_3+16d_2^2 .
\end{aligned}
$$
The first line also holds with the absolute value **inside** the prefix expectation because $\mathbb E_m A=0$ at each prefix. Taking the absolute value after averaging the masks is essential here.

If an opening is present, use its [independent conditional moments](../shortspan/openings.md#why-four-columns-work) with $n=157353$. For the fourth moment of $Y+A+O$ replace f by
$$
      f'=f+0.004f^{3/4}+6nv+8n\cdot397f_1+3n^2.
$$
Indeed $|\mathbb E_m O|\le.001$ and $|\mathbb E_m O^3|\le2n\cdot397$. Hölder applies to the cubic term in $Y+A$ after taking the prefix mean. In columns without an opening use $f'=f$.

Finally define the prefix norm
$$
       M_*=\|Y+A+B+J+O\|_{4,m}.
$$
The norm triangle inequality **at each prefix**, followed by Jensen for the fourth root, gives
$$
      \mathbb E[1_G M_*\mid E]\le(f')^{1/4}+2b_p+19.
$$
This order requires only the first conditional moment of b. The proof keeps the common masks for every cross term.
