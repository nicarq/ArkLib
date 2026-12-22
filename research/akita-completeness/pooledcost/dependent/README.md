# A low digit cell with arbitrarily dependent source images

[The sharper power estimate](powers.md) proves (1) with 14 slots at six bits, 17 at 26 bits and 25 at 61 bits. Its resource cutoff needs only 17 active slots per qualifying cell. The calculation below gives the earlier bound independently.

Use the same [fixed honest input and shared ideal setup](../../historymass/README.md#experiment) as in the [column calculation](../coupled/README.md). Fix setup-independent choices through the raw L0 proposal, including the ordinary query. On passing L0 coefficients form an L1 low cell x of 128 logical digits before packing. Extend it through any later stop by balanced residues. The cell has S2 position $48c+k$ where $0\le c<256$ and $0\le k<16$. Use the [actual masks](../../refs/stream.rs), [corrected L0 radix](../../reference/model.py) and [L1 placement](../../moving/history.hpp#L114).

Among the slots of S1 column c at flattened positions $16768+11i+u$, $0\le i<1024$, $0\le u<11$, call a slot active if root row i is nonzero. Let h be any listed number of active slots that can be chosen. With $f$ **any fixed real test** on the 128 residues, put $\bar f=\mathbb E_* f$, $v=\mathbb E_*(f-\bar f)^2$ on the independent uniform 16-digit grid. Then
$$
  \mathbb E_U\left|\mathbb E_{\rm L1}[f(x)\mid U]-\bar f\right|
       \le 2^{-b}\sqrt v .
       \tag{1}
$$
The outer mean uses one shared raw setup U. The inner mean uses the original raw L1 masks. The test may be chosen from the fixed data above. The result imposes **no rank, period, sign or joint distribution condition** on the active rows. Repetition of a single row is allowed.

| h | 28 | 29 | 30 | 32 | 34 | 36 | 38 | 40 | 42 | 44 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| b | 6 | 9 | 12 | 17 | 25 | 32 | 38 | 44 | 50 | 55 |

The absolute value is **inside** the setup mean. One can multiply the conditional difference by any weight of magnitude at most one depending on the setup. The test itself must stay fixed. The result gives neither a joint grid over different cells nor a total variation estimate averaged over setups. In particular, one cannot first look at the setup and then choose the event on x.

## An energy consequence

On the independent grid let p be the probability that the packed energy exceeds 8200 or the spectral quantity R exceeds 38000. The two quantities are those of [the high-input estimate](../../highcost/high.md#bounds-on-any-reached-event). Using the 32 weights of one, 96 weights of two and its degree-44 spectral moment gives $p\le789098\cdot10^{-21}$. [resources.py](resources.py) uses the earlier spectral comparison directly on the reference grid, with no transfer factor. This comparison is a written hypothesis. By (1) the raw mass for this union on x is at most $p+2^{-b}\sqrt p$. Remove stops on the nonnegative event before the comparison, then pay [the early transfer](../guards.md) on the retained mass.

For every fixed input the selected probability of reaching L2 with **any** such violation on a low L1 cell having at least 36 active slots is below $3.261\cdot10^{-12}$. The [arithmetic](resources.log) pays 1.000421 and sums over at most 4096 cells. For 32 slots the ceiling is $8.81444\cdot10^{-10}$. All 4096 cells qualify at these levels whenever at least 1,016 or 1,012 root rows respectively are nonzero, since the 44 indices in a column are distinct. More generally, test each c separately. On the complement use $(8200,38000)$ instead of $(14336,103000)$ for each such cell in [the 60-cell sums](../coupled/cutoffs.md#high-inputs), even when further events depend on all of them. This only estimates one input to the original pricing calculation. The unrestricted probability for the entire response remains open.

## One frequency and one slot

For any nonconstant character y on the logical cell, the conditional mask mean factors over the rows of S1. This uses addition modulo 16 before a failed digit decomposition is discarded. There is no field wrap at the possible L1 response magnitudes. Each chosen T0 slot belongs to a distinct row. Drop unchosen factors in modulus. With $\psi_i$ the mask mean for slot i,
$$
 B_y=\mathbb E_U\left|\mathbb E_{\rm L1}[\chi_y(x)\mid U]\right|
       \le\prod_{i=1}^h(\mathbb E_U|\psi_i|^h)^{1/h}.
$$
Thus only the marginal of each selected slot is needed. Each nonzero matrix row gives a uniform image in the large ring by [the short-unit argument](../../carry/argument.md#local-linear-observations). Use the [single-slot grid](../slots.md#a-single-field-word) separately for each factor. Its density is at most $\rho=(2^{32}/q)^{512}$, $q=2^{32}-99$. A slot has eight consecutive planes in the stream with groups of eleven. Hence at most one top plane occurs. Among the 44 available slots, 32 have a top and 12 have none, as checked in [cells.py](cells.py). The lower digits are independent uniform on eight consecutive values. Each top digit, given all the lower digits, is independent uniform on four consecutive values, possibly shifted.

Read the label in sixteen lanes of eight consecutive taps. At mask shift s the phase before a sign is $\exp(2\pi i z_s/16)$, where
$$
 z_s=\sum_{\ell=0}^{15}\sum_{j=0}^{7}y_{16j+\ell}\,d_{\ell,8k+j-s}\pmod {16}.
$$
Here $d_{\ell,a}$ is the slot coefficient at $16a+\ell$ extended by negacyclic signs when a wraps modulo 128. Different lanes use disjoint underlying field words on the marginal grid. Averaging the sign gives $\cos(2\pi z_s/16)$. Use the [signed colex product estimate](../coupled/middle/README.md#weighted-colex-bounds), discarding the last two shifts. For
$$
 F(x)=\exp[-.185h(1-\cos(2\pi x/16))]
$$
the h-th power of the absolute support mean is at most
$$
 (1+10^{-18})^h \sum_{a=0,8}\prod_{s=0}^{125} F(z_s+a).
$$
The two orientations obey the same grid bounds below. Put $q_K$ equal to the largest average of F on a coset of the order-K subgroup of $\mathbb Z/16$.

## Projections in one lane

A lane of order K has labels divisible by $16/K$ with at least one odd quotient. After dividing by $16/K$, the map from that lane's 128 coefficients to **any 121 consecutive shifts** is onto modulo K. Indeed modulo two the rows are consecutive translates of a nonzero polynomial of degree at most seven, up to reversal. Rotate the start to zero. No nontrivial combination can vanish, since its product has degree at most 127 and is nonzero before reduction. An odd minor stays invertible modulo K. This works also on subsets of the consecutive shifts.

Keep the first 121 shifts and freeze all other lanes. For $K=2,4$ the 128 coefficients of this lane reduce to independent uniform residues including the top. For $K=8$, comparing to that uniform grid costs at most $2^{16}$ in a slot with a top. Each of the sixteen possibly shifted top digits has conditional point mass at most $1/4$. The other 112 have point mass $1/8$. In a slot without a top the cost is one. This proves $q_K^{121}$ times the indicated cost for the product. The same bounds apply if other lanes have larger order, because their contributions are arbitrary offsets at each shift.

For $K=16$ use the odd minor to determine the 121 pivot digits uniquely after fixing a target and nonpivots. In a slot with a top there are at most $8^7$ nonpivot strings, since the possible top digits together lie in $[-2,2]$. Any full string has probability at most $8^{-128}2^{16}$. Thus the comparison to 121 independent uniform 16-residues costs at most $2^{137}$. Without a top use $2^{121}$. These single-lane estimates are most useful for sparse frequency patterns.

## Many order-16 lanes

Suppose t lanes have order 16. Without a top keep 121 shifts. With a top use 103 shifts avoiding the top in all eight taps. The 112 consecutive lower rows admit 105 consecutive starting positions. Deleting the two colex exclusions leaves at least 103, and we take exactly 103. Put r equal to the chosen count.

For these reads the inputs in the t lanes are all independent uniform eight-valued digits on the single-slot grid. Their linear maps $A_i$ to the r shifts each have an odd minor by the projection argument. If $\phi(j)$ is the Fourier mean of a uniform digit on $[-4,3]$, put $L_t=\sum_{j\bmod16}|\phi(j)|^t$. The maximum density of the sum of the t contributions with respect to the uniform grid of r outputs is at most $L_t^r$. In fact Fourier inversion bounds the density by
$$
 \sum_\lambda\prod_{i=1}^t\prod_s|\phi((A_i^T\lambda)_s)|
 \le\prod_{i=1}^t\left(\sum_\lambda\prod_s
       |\phi((A_i^T\lambda)_s)|^t\right)^{1/t}\le L_t^r .
$$
For the last inequality keep just the r coordinates of each odd minor. The projected transpose permutes the frequencies of length r. This gives $(L_t q_{16})^r$ for the product, even with fixed offsets from all other lanes.

In a slot with a top use 14 further shifts. In one order-16 lane take the first tap j with **nonzero** label. Align that tap with each of the sixteen top rows, then retain any fourteen shifts outside the two colex exclusions. Their tap windows meet the top, so they were not used in the preceding calculation. Freeze the lower digits and all other top digits. Integrate the fourteen top pivots in increasing row order. A later selected factor cannot use an earlier pivot, since its first nonzero tap is later and the span is at most seven in a length-128 cycle. Each average costs at most
$$
 T=\max_{u\ne0,v}\ \frac14\sum_{i=0}^3 F(v+iu).
$$
The non-top factors remain unchanged during this integration. Multiply the preceding bound by $T^{14}$. This proof needs no independence of a top digit from its own lower digits.

## Summing the errors

Take the best bound per slot, capping it at one before the common factor. For order 16 use the t-lane estimate, the one-lane estimate, and the lower-order estimate if there is another lane of order 8 or 4. If the two slot bounds are P without a top and H with one, use
$$
 B_y\le 2\rho(1+10^{-18})^h
       \max_{\max(0,h-12)\le m\le\min(h,32)}
           (P^{h-m}H^m)^{1/h}.
$$
Only one endpoint is needed. This step combines the separate grid densities by Hölder.

There are $K^{128}-(K/2)^{128}$ characters of exact order K. At order 16, choosing the t primitive lanes and their labels gives $\binom{16}t(2^{32}-2^{24})^t$ possibilities. For the remaining lanes separate maximum orders 8, 4 and at most 2 by differencing the counts $K^{8(16-t)}$. [The arithmetic](cells.log) checks the total count $2^{512}-1$ and $\sum_{y\ne0} B_y^2\le 2^{-2b}$, using the upper bounds above. Cosines and exponentials are enclosed using the [rational angle calculation](../coupled/middle/angles.py). The powers in the geometric mean are rounded up to a grid of mesh $2^{-800}$ and the upper root is checked by raising back to h.

Finally expand $f-\bar f$ in normalized Fourier coefficients. Apply the triangle inequality before averaging over U, then Cauchy between the **averaged** absolute biases and the fixed absolute Fourier coefficients. Parseval gives v for the latter square sum. [DependentCell.average and event](../pool/modules/DependentCell.lean) verify this last finite inequality given the expansion and the two square sums. The physical factors, Fourier comparisons and enumeration supplying these hypotheses are written or executable.
