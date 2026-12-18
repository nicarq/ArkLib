# Conditional moments for the whole carried middle digit

## Ten late rows even after the early products

Use the periodic input hypotheses from [the 300-image proof](../unseen/argument.md#claim-and-scope). We need one projection at a time. Expose $T_0$ and the coins fixing the L0 responses. The first 256 tape entries are still uniform because later columns repair changes to $T_0$. The [seven early and five late blocks](../rotloss/rows.md#layout-and-scope) use fourteen early T1 rows of period 30 and ten late rows of period $11p$. The later rows read only the T0 digits. They are shifts by 256 in a string of $11p$ big slots. Their row positions advance by four, so the orbit step still has order 11. Work separately in each big field factor.

The [existing entropy bound](../unseen/argument.md#step-1-entropy-in-t1) gives orbit dimension at least six except on mass below $2^{-4083}$ before selection. When the orbit dimension is at least six, **all ten nontrivial frequencies occur**. This sharpens the projection without a further probability cost.

Each big slot contains 2,048 coefficients in $[-4,3]$. In the field factor write its variable as $X$ and $Y=X^{256}$. Then $Y$ has order 16 and degree four. A primitive eleventh root $T$ has degree five over $\mathbb F_q$ since $q=2^{32}-99$ has order five modulo 11. The compositum with the degree-1,024 field has degree 5,120. Over $\mathbb F_q(Y,T)$ of degree 20 the powers $1,X,\ldots,X^{255}$ are a basis, since $X$ generates this extension of degree 256.

Suppose a nontrivial frequency is missing. Choose the corresponding primitive $T$. In every length-eleven orbit of slots and each of the 256 lanes, a polynomial
$$
 P(Y,T)=\sum_{u=0}^7\sum_{v=0}^{10} d_{uv}Y^u T^v,\qquad |d_{uv}|\le4
$$
then vanishes in the degree-20 field, by the basis just described. Reversing the Fourier convention replaces $T$ by its inverse and makes no difference. Consider multiplication by $P$ on the rank-80 integer ring $\mathbb Z[Y,T]/(Y^8+1,\Phi_{11}(T))$. Evaluation onto that field is surjective after reduction modulo $q$. The multiplication image lies in its kernel, so at least 20 Smith factors are divisible by $q$ if the determinant is nonzero.

Over the complex numbers the determinant is the product over eight primitive sixteenth roots and ten primitive eleventh roots. Including $T=1$ in the sum of squared evaluations gives $88\sum d_{uv}^2\le88^2\cdot16$ by orthogonality. Hence the absolute determinant is at most $1549^{40}<q^{20}$ by arithmetic-geometric mean. [lateNorm](ShiftPrice.lean) checks the divisibility contradiction. The rational algebra is a field since the two conductors are coprime and $\varphi(176)=80$. Zero determinant forces $P$ to vanish there. A polynomial of degree at most ten in $T$ must therefore be a multiple of $\Phi_{11}$ over $\mathbb Q(Y)$. Its eleven coefficient vectors coincide, by the power basis in $Y$.

Every orbit would be constant, contradicting dimension at least six. Thus all ten nontrivial modes survive in both factors. Now take the intersection with the early span on the actual 256 positions. Any common vector has periods 30 and $11p$ there, so the length-30 sequence is invariant under translation by $11p$ since $30+11p\le256$. Its period divides two. Such a vector is fixed by the step of the late orbit. A combination of ten consecutive late vectors lying in this intersection would give a polynomial of degree at most nine vanishing at ten distinct nontrivial modes. It must be zero. The ten late rows are independent modulo the early span. Their T1 products are jointly uniform **given all fourteen early products**, by linear projection in both factors.

## Groups and retained masks

For the periodic cases use the [previous early rotation argument](../pairenergy/periodic.md#products-needed-by-a-moment). When two columns differ, outside the weighted-ball event split the fourteen early rows into runs of 6, 6 and 2. Each run gives independent products. For equal columns, use seven groups of two, outside the two-row exception. The rank assumption then forces $p\le2$ since equal columns give matrix rank at most one. The [two concrete examples](../rotloss/rows.md#a-joint-projection-allowing-repeated-rows) have their own joint projection of three early templates and ten late products. A translated occurrence uses the original underlying word for counting dependencies.

Call the early multiplicity $h=3$ for unequal columns or the two examples and $h=7$ for equal columns. The late multiplicity is one. In particular no group of late rows needs to pay for the dependency between separate early groups. On each such local comparison the [earlier selection factor](earlier.md) is applied only once.

At a fixed prefix let $\mathbb E_B$ integrate the fresh masks from set $B$ of [the high-pair split](earlier.md#splitting-the-high-pair), leaving all masks in $A$ fixed. Write $M$ for the carried middle energy **minus 9,632** in one column, including every frequency. We construct a nonnegative function $D_n$ of the prefix such that
$$
 |\mathbb E_B M^n|\le D_n,\qquad n=1,2,3,4,
$$
simultaneously for all fixed settings in $A$. This gives a bound on the signed conditional moment. For odd powers it does not bound the conditional absolute moment. Below $\|D_n\|_p$ refers to earlier histories only, restricted to the relevant row events.

## Equal output indices and frequency buckets

For each output use $g(z)=y(z)^2-43/2$ with the [actual carry](../characters/law.md#statement). A partition of $n$ labelled positions into classes of sizes $r_1,\ldots,r_c$ specifies exactly which output indices repeat. For the distinct indices expand $g^{r_i}$ on the parity grid modulo 256. Do this after the supports have been fixed. Signs do not affect parity. The constant is known on either grid. Frequency 64 vanishes because $g$ is constant on consecutive runs of eight parity samples. Group the other frequencies with their conjugates. For each frequency take the larger of the two amplitude bounds, then sum within each bucket
$$
 \{0\},\ \{1\},\ \{2\},\ \{3\},\ [4,60],\ [61,63].
$$
[The checker](carried_modes.py) computes the spectra with directed rounding. Only distinct indices with a nonzero label count toward the new number $m$ of occurrences. The four weight sums $\sum_i w_i^r$ are $448,832,1600,3136$. After applying the uniform bound below for distinct indices, enlarge the total weight by allowing the full product of these sums. Multiply by the partition count $n!/(\prod_i r_i!\prod_r m_r!)$, where $m_r$ counts parts of size $r$.

Average the retained signs and supports. For the signed phase vector $v$ use the [colex estimate](../powers/argument.md#two-facts-about-the-colex-law)
$$
 \Phi(v)=\prod_{b,s}\exp(-\rho_s\,\ell(v_{bs})),\qquad
 \ell(x)=1-|\cos(\pi x/128)|.
$$
Use $\rho_s=.245$ for shifts 0–120, $.190$ for 121–125, zero otherwise. The product keeps just the twelve designated blocks, all in $B$. Phases from fixed masks have modulus one. The sum over the actual labelled terms with their absolute coefficients times $\Phi$ defines an envelope $D_n$. The bucket calculations bound its norm. They do not replace each realized $\Phi$ by its average before taking the norm.

## A site estimate for every nonzero frequency

Use [the digit read counts](../rotloss/average.md#how-many-factors-use-a-digit). At outer order $p\ge2$ and block multiplicity $h$, the site exponent is $t=2mhp\cdot.245$. In the periodic case first integrate all late products given the early ones. For the early runs apply Hölder across groups, then the product inequality for at most $2m$ uses of a word within a group. For the examples the early template count gives at most $2mh$ uses directly. A site has at most $2m$ independent field words. The combined density and selection multiplier is at most 1.0023 as in the earlier second-norm proof, since $p\ge2$. When $m=0$ take the constant cost directly.

At a site, a singleton of label $k$ uses one uniform radix-16 digit. An unshared packed occurrence uses two with magnitudes $k,k$. Two occurrences sharing a packed pair use coefficients of magnitudes $|k-l|,k+l$. Signs and wrap can be absorbed by translations or reflection. For a sorted list $c$ of the resulting positive coefficients, bound
$$
 \max_{v\bmod128}\mathbb E\exp\left[-t\,\ell\left(v+\sum_i c_i X_i\right)\right]
 \le \exp(-t\,a(c,t)),
$$
using independent $X_i$ uniform on $0,\ldots,15$. Circular convolution gives the left side. The software bounds the kernel from above using [certified cosine losses](../powers/fees.txt). For positive $x$ it bounds $e^{-x}$ between $(1-x/2^{32})^{2^{32}}$ and $(1+x/2^{32})^{-2^{32}}$ with outward integer rounding at each square. The rate is rounded down to a multiple of $10^{-8}$. Concavity of the power $190/245$ extends the bound to lighter shifts.

* For labels up to three, enumerate every singleton and matching of shared pairs. Use the minimum of $a(c,t)/\sum c_i^2$. Each output contributes its squared label at least $2(121\cdot.245+5\cdot.190)-32\cdot.245=53.35$ times in weighted units. This uses [packedPair and oneSiteWeight](ShiftPrice.lean), including shared pairs.
* If any label is 4 through 60, one surviving coefficient has distance at least four modulo 128 at every shift. If both $k+l$ and $k-l$ were within three of multiples of 128, $2k$ would be within six. See [bigLabel](ShiftPrice.lean). Retain this coefficient, maximize over the other terms as offsets and use the minimum one-digit rate over 4 through 64.
* Otherwise, if labels 61 through 63 occur, any such label works unless paired with another in that range. An odd number leaves one available at each shift. For even count $e$, fix one such index and discard at most $32(e-1)$ shifts since a specified pair shares digits at most 32 times. Retain weight $30.595-.245\cdot32(e-1)$. The paired labels 63 and 63 show why treating them like ordinary large frequencies would be invalid.

Sum seven early and five late block losses, exponentiate with the negative sign and use the triangle inequality over the weighted terms. [The output](carried_modes.log) includes 2,064 directed site comparisons. The orders in this table pay for dependence with the raw terms.

| Early multiplicity | $\|D_1\|_8$ | $\|D_2\|_4$ | $\|D_3\|_{8/3}$ | $\|D_4\|_2$ |
|---|---:|---:|---:|---:|
| 3 | 265 | 452854 | 326391269 | 582031571788 |
| 7 | 339 | 600833 | 611585603 | 1220734846093 |

[The next step](joint.md) uses the lower orders from the same file for the first and second moments.
