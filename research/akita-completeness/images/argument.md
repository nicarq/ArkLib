# Image and partial-opening energy at the existing proof size

Private research note, 16 December 2026. This studies the [30-variable fp32 dense schedule](../witness/input/fp32_dense.aks) at [73,231 bytes](../refs.md) using the direct one-group, one-chunk route. L0 is the root. All changes concern the analysis. There is no new entropy, setup, test, nonce, prover step or verifier step. The arbitrary-root completeness problem is open.

The previous [single-row calculation](../single/argument.md) needed an explicit upper bound on partial-opening energy in addition to the image assumption. Here are three ways to pay these costs, each with its own scope.

* [Sparse and dependent inputs](#sparse-and-dependent-inputs) have deterministic bounds or need only marginal image comparisons. No randomness of the partial openings is required.
* [A smaller setup disclosure](rank.md) gives four to eight concrete T3 images and one partial on the earlier honest root family. The joint energy of the eight and the partial exceeds 1,250,000 with ideal joint mass below $2^{-199}$ under the stated placement limits. The first four and the partial have a result without those limits.
* [The dense comparison](#dense-comparison) controls the low plane, all 96 images and all 12 partials together. It needs a law of the earlier inputs. The [partial argument](partial.md) also gives a mean below 1,389,697 for every fixed legal S3 and shows why a separate tail cannot follow from one fresh row alone.

## Model and energy units

Use the [one-draw experiment](../carry/argument.md) with a fixed honest root and point independent of setup. Repeated matrix addresses read the same tape. Start with uniform scalars over $\mathbb F_q$, $q=2^{32}-99$, and independent ideal oracle answers at fresh labels. Use the [likelihood comparison](../rank/bands.md) with $\mathbb E L^{10}<64$ to reach the independent ideal scalar model, and the [earlier factor 1.009](../joint/admission.md) through L2. These assumptions do not follow solely from the deployed seed. All bounds include reaching a specified class. There is no normalization by its probability. Drop gates only in nonnegative upper bounds with the appropriate independent tapes drawn in advance.

The input energy at L4 is
$$
 E=U+H+T+P+C .
$$
Here $U,H$ are the weighted low and high response digit planes of L3, $T$ the 96 T3 image digit energies, $P$ the 12 full-ring partial digit energies, and $C\le49,152$ the binary and alignment cost. Use the [earlier L4 calculation](../single/admission.md), including its filtered challenge and covariance assumptions. Each L4 attempt succeeds with probability at least 0.029 when $E\le24,200,000$. The same conclusion holds up to 24,950,000 when the L4 off-diagonal Gram Frobenius norm is at most 20,500,000.

For uniform raw rings, [the digit comparison](../extension/notes.md) yields exponential moment at most $e^{896n\theta}B(\theta)^{32n}$ for $n$ independent $R_{128}$ outputs, where
$$
 B(s)=(2^{32}/q)^4 B_1(s)^6 B_2(s)^{18},\qquad
 B_j(s)=\frac1{32}\sum_{v=-16}^{15}\exp(sjv^2).
$$
Each four physical scalar coordinates have weights $1,2,2,2$ after the next trace packing. Each centered scalar has at most four lifts of the six low base-32 digits. The top digit has absolute value at most two. A single arbitrary output costs at most $224(6\cdot256+4)=344,960$.

## Sparse and dependent inputs

Let $k$ be an upper bound on nonzero S3 rows, $m$ an upper bound on the size of the union of their occupied column indices. All statements concern a selected L3 response. A zero row gives eight zero images and a zero partial. Every untouched column gives zero response. Hence
$$
 E\le 114688m+9\cdot344960k+49152 .
$$
This needs no setup law or rank assumption. At the smaller L4 cap it covers the following pairs.

| Nonzero rows at most | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Union of occupied positions at most | 183 | 156 | 129 | 102 | 75 | 48 | 21 |

For example, the four-row condition allows 408 nonzero polynomials with coincident column sets. This complements the [earlier 26-entry argument](../extension/notes.md). With $U\le11,000,000$ and $H\le1,300,000$, even four fully occupied rows fit the larger cap since $12,300,000+36\cdot344,960+49,152=24,767,712$.

Here is a less restrictive **image-only** test for higher $k$. Use the same $U,H$ bounds, or substitute the direct test $U+H\le12,300,000$. Keep $P\le344960k$ even on the worst endpoint. On one common pre-L3 submeasure group up to $8k$ image slots into $c$ groups of fixed sizes $n_g$ (pad with zeros). For each group require a marginal law dominated at cost two by $n_g$ independent uniforms, allowing deterministic zero slots by omission. More precisely, its exponential moment must be bounded by $2 e^{896n_g s}B(s)^{32n_g}$ at the indicated $s$. Each group can use a **different** observation tree. It need only reproduce this group's images. It can discard every other output, the partials, response, and irrelevant earlier answers. If choosing groups adaptively, the stated marginal bound must hold after that choice. A separate bound for each possible choice cannot be substituted without a charge.

Hölder on the original submeasure bounds the full image moment by $2e^{896(8k)\theta}B(c\theta)^{256k/c}$. This is a pre-nonce tail, so no L3 union factor. The [outward calculation](sparse.py) uses the threshold $\text{cap}-12349152-344960k$ for $T$ and the tenth-moment transfer. Exponents refer to the joint mass of the image excess on that class.

| L4 cap | $k$ | Groups at most | Ideal bits |
|---:|---:|---:|---:|
| 24,200,000 | 6 | 48 | 307 |
| 24,200,000 | 7 | 32 | 195 |
| 24,200,000 | 8 | 10 | 182 |
| 24,950,000 with Gram test | 7 | 56 | 173 |
| 24,950,000 with Gram test | 8 | 20 | 188 |
| 24,950,000 with Gram test | 9 | 4 | 196 |

In particular at six rows (seven with the Gram test) even separate single-image comparisons suffice. The rows can agree. These are criteria, with no assertion yet that all such root histories have the required marginals. The [exact totals](sparse.json) include the optional low/high and histogram allowances described below.

## Dense comparison

Fix one row of the following table in advance. Require the three comparisons below on the same uniform one-draw submeasure. Use a common history containing any auxiliary labels necessary for the tests. It is enough to have the stated marginal bounds for the relevant observables. The reference variables need never be jointly independent across the three comparisons.

| Number of T groups $c$ | $u$ for $U+T+P$ | Raw L3 allowance $W$ | $H$ allowance | Excess bits | Covered exhaustion bits |
|---:|---:|---:|---:|---:|---:|
| 1 | 23,600,000 | 1,100,000,000 | 1,300,000 | 172 | 172 |
| 2 | 23,700,000 | 1,000,000,000 | 1,200,000 | 174 | 173 |
| 3 | 23,800,000 | 900,000,000 | 1,100,000 | 174 | 173 |

1. For $U$ use [one free row per position](../single/argument.md) at cost at most two. Its index can vary with position. Labels, signs, placements and the band score must be available before the fresh endpoint and nonce. The anchor digits are independent in the reference law. The response offsets can depend on the challenge but must exclude the free digits. For the weak-row fallback we need $U$ and the selected band to be independent of the fresh endpoint given the pre-endpoint data and candidate tape.
2. For $P$ use the [lane law](partial.md) at cost at most two over pre-endpoint data, with up to eleven full rows of type $(d,a)=(9,6)$ and one further row of type $(6,16)$ or stronger. The latter permits just 64 positions on a coordinate face with independent four-digit $K$ entries given previous lanes and fixed offsets elsewhere, in particular positions 0–63 before the compression suffix. It remains to show the actual law has such a comparison. The union of strong failures is below $2^{-203}$ at uniform setup with the density charge. Among the weak lanes the failing endpoints have mass below $2^{-112}$ **for each pre-endpoint history**. Tests computed from reference labels must be coupled to the actual pre-endpoint history before drawing the endpoint. Skipped zero rows cost nothing.
3. For $T$ use [internal joint uniformity in $c$ groups](../joint/argument.md) or deterministic zero outputs on eligible affine fibers. For each group the observations need only fix the other quantities in the weighted moment, including $U,P$, band membership and the relevant endpoint test indicators, and give that group's uniform comparison. A common observation fixing all S3 is sufficient. One can use different trees for separate groups by applying Hölder to the common measure **weighted** by $e^{\theta(U+P)}$ and the indicators. Each factor then integrates only $e^{c\theta T_g}$ on that measure. Drop each good-rank restriction after that integration on a full affine fiber. The resulting bound on the remaining weighted moment must use the same comparison as in items 1 and 2. No assumptions about independence of T3 from setup-derived S3 outside the certified fibers are made.

The [actual row-9 law](rank.md) supplies only a piece of these requirements. In particular the other 88 images and other 11 partials have no such certification there.

### Weighted moment and selection

For each branch use the [previous band decomposition](../rank/bands.md) and [signed-gap refinement](../single/argument.md) for one fresh L3 candidate. Each positive band tests its own exponential parameter. Take the first passing band. Its mass is bounded by the previous rejection bound $m$ uniformly for each earlier label. On the last rejection, take the minimum signed gap among the used masks and bound the band by the smaller of $2^{-52}$ and 12 times the one-mask gap bound. The masks can be identical across positions.

For a band choose $r>1$, $a=(r-1)/r$, $s=i/10^6$ and $\theta=as$. Let $G$ be the per-site central moment upper bound at $s$, after the position average. The previous argument gives at most $2mG^{512}$ for the band-restricted expectation of $e^{s(U-9805824)}$. For $n$ partials on passing tests the corresponding bound for $e^{r\theta(P-896n)}$ is $5mB(r\theta)^{32n}$. The band mass can be charged here because the candidate is independent given earlier data. The endpoint lemma gives the partial comparison without any conditioning on a selected candidate.

First integrate images as above with the top energy 86,016 and factor $B(c\theta)^{3072/c}$. Apply Hölder with weights $a,1/r$ to $U$ and $P$. For $n=12$ the band contribution to exceeding $u$ is at most $mz^{1/r}$ where
$$
 z=2^{r-1}5\,
 \left[G^{r-1}B(c\theta)^{6r/c}
 e^{-r\theta(u-9805824-86016-896n)/512}\right]^{512}
 B(r\theta)^{32n}.
$$
For weak test failure use $n=11$, decrease $u$ by 344,960 and multiply $z$ by $(2^{-112})^{r-1}$. Indeed the endpoint test costs at most this per-history probability before raising the $U$ factor to the Hölder power. The other eleven partials can drop the weak-failure indicator. This accounts for the padded row without charging an isolated $2^{-112}$ against a much smaller target.

The likelihood moment on each band is at most $64m$ since the pointwise candidate band mass is at most $m$. The ideal band contribution is therefore at most $m(64^rz^9)^{1/(10r)}$. The [rational program](joint.py) rounds this bound upward, sums both branches, and multiplies by $4096\cdot1.009$. Strong failure is independent of the L3 candidate index and is charged once with the earlier multiplier and change of measure. The [full table](joint.json) lists all 114 parameter choices and bounds. Floating search merely selects $r,i$.

### Admission and missing mass

Use the [L3 raw response estimate](../joint/argument.md) on the support test $D_0+25F_3+300L_3\le W$, with $L_3$ the nonnegative spectral upper bound. The excess mass is below $2^{-200}$ over the candidates. The [mixed low-plane estimate](../single/mixed.json) charges $2^{-204}$ for $U>11,000,000$. The triangle inequality on $32h=z-u_{\rm low}$ gives $H\le(\sqrt W+\sqrt{11000000})^2/1024$. Rounding up gives the stated high allowances. Alternatively require that high bound directly. Each line then has $E\le24,950,000$ and requires the L4 Gram test above.

For one fixed choice sum the excess, these two bounds and $(971/1000)^{4096}$. The last column also allows $2^{-237}$ for L3 exhaustion **on the histogram class** and a $2^{-6906}$ reserve for separately proved earlier rank exceptions. A reserve does not prove any rank estimate. Additional failures must be charged separately. Each table row is an alternative, not a simultaneous bound on an adaptively chosen union.

The outstanding step for arbitrary honest roots is to bound histories outside these classes or control their total energy by another argument. This includes repeated or dense setup-dependent rows, the actual extent of partial randomness after compression, failed image ranks, support and Gram exceptions, and other levels. The [previous exceptional prefix](../reachability/prefix.md) precludes simply replacing that work by a uniform pass guarantee at each history.
