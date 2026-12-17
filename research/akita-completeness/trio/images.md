# Energy of images and partials with only 16 fresh positions

Use the [model and scope](argument.md). Rows 8, 9, 10 consist entirely of T2 digits. The 70 previously certified T2 outputs give indices 160 and 161 at positions 496 through 511 of row 8, indices 162 through 225 filling row 9 and indices 226 through 229 at positions 0 through 31 of row 10. For these observables alone we need no compression data from row 11. The proof uses the [pinned placement and row-major ordering](../placement/argument.md).

## Four different observations

The [T2 rank proof](../placement/rank.md) rules out a dual relation with any designated nonzero coefficient using directions supported in just its own A2 output row. Imposing observations on disjoint slots leaves that restricted relation unchanged. The additional rows are fixed before using uniformity on a fiber. Bad leaves are charged in the original measure. To be precise, the earlier count bounds even the event that the **restricted** dual identity exists. A statement solely about joint rank before extra observations would be insufficient.

| Desired images | A3 rows disclosed | T2 indices kept random given all other T2 |
|---|---|---|
| Row 8, first two | 0, 1 | 161 |
| Row 8, next two | 2, 3 | 160 |
| Row 8, last four | 4 through 7 | 160, 161 |
| Rows 9 and 10 together | All eight | 164 through 169, 174 through 179, 226 through 229 |

These are separate comparisons on a common measure. The [disjointness check](certificate.py) verifies every slot against the T2 proof windows. After fixing only the required A3 rows, each chosen block of $m$ T2 polynomials is uniform on a good affine leaf. Raw values inject into strings of $1024m$ balanced base-16 digits. Thus the relevant submeasure is bounded by the product of the labels and independent uniform logical digits times $D=1.001$, since $(2^{32}/q)^{128m}<D$ for $m\le70$. Extend digit maps to all strings for the upper bound. The comparison holds for all nonnegative functions and does not assert conditional independence under the actual protocol.

## Small projections suffice for a moment

Fix a group of $n$ images with $m$ independent raw T2 polynomials in that comparison. Given the labels, the group is a matrix times the $8m$ packed inputs plus a translation. The translation can depend on the matrix and earlier data. It must be fixed before those input digits vary.

For two distinct input strings one packed difference polynomial is nonzero by invertibility of $\psi$. Its coefficients have absolute value at most 32. In each of the two CRT fields reduction takes pairs to $a\pm ib$ with $i^2=-1$. Vanishing forces $a^2+b^2=0\bmod q$, hence both zero over the integers by shortness. Thus the nonzero difference is a unit. For the unconditional uniform A3 seed, its image difference is uniform over the entire product. In particular the collision probability on any $j$ selected distinct scalar coordinates is $q^{-j}$.

For each such subset $J$ let $\delta_J(A)$ denote twice the variation distance to uniform of the projected image of the fresh digits, at seed $A$. It is invariant under translation of that projection. Averaging the squared probabilities over seeds gives a collision probability at most $q^{-|J|}+2^{-4096m}$. Subtract $q^{-|J|}$ and apply Cauchy–Schwarz over coordinates and then seeds. This gives
$$
 \mathbb E_A\delta_J(A)\le 2^{16|J|-2048m}.
$$
This argument uses the seed marginal **before conditioning on the earlier observations**. After the digit comparison all dependence on the offset disappears from the error bound. For nonnegative functions of the seed the retained earlier-label submeasure is bounded by its unconditional marginal.

Write $Z$ for the weighted sum of the first six digit squares of this group, centered at $n\cdot224\cdot513$. The top plane contributes at most $896n$, so charge $115808n$ before $Z$. Each centered scalar square sum is bounded in absolute value by 1,023. Thus $|Z|\le R=224n\cdot1023$. For the $j$th moment of $Z/R$, sample $j$ scalar indices independently with probabilities proportional to their weights. The product of the corresponding normalized scalar scores is bounded by one and uses at most $j$ distinct coordinates. Therefore the moment error is at most the **average** $\delta_J(A)$ over sampled index lists. No factor counting the lists is necessary. [Finite weighted inequality](Trio.lean).

The first three comparisons in the table need only the averaged error for each order. For row 10 we need a uniform bound on good seeds before integrating row 8. Markov and a union over orders $j\le300$ give error at most $2^{-2800}$ per normalized moment except on mass below $2^{-580}$. For row 9 the complete output projection suffices. Its mean error is at most $2^{-8192}$, so use $2^{-4000}$ except on mass below $2^{-4000}$.

## Capped exponential estimate

Use the upper bound $M_n(t)$ for the centered uniform-output moment under either sign of $t$,
$$
 M_n(t)=\left[(2^{32}/q)^{128}B(t)^{192}B(2t)^{576}\right]^n,\qquad
 B(t)=\tfrac1{32}\sum_{x=-16}^{15}e^{t(x^2-85.5)}.
$$
This uses the [four-lift count](../extension/notes.md). Write $S_n(t)=M_n(t)+M_n(-t)$. For even $k$ with normalized moment error at most $\delta$, positive $v$ and cap $g$, the expectation of $(Z/g)^k$ is at most
$$
 C=\frac{k!S_n(v)}{(vg)^k}+\delta(R/g)^k.
$$
This follows by retaining the even coefficient in $e^{vz}+e^{-vz}$ and then comparing moments. It bounds the cap failure mass.

Let $L_k$ be the degree-$k$ exponential Taylor polynomial. For $z\le g$, Taylor's integral remainder through order $k-1$ divided by $z^k$ is nondecreasing in $z$ and at $g$ is at most $e^{tg}/g^k$. Since the extra order-$k$ term is nonnegative,
$$
 e^{tz}\le L_k(tz)+e^{tg}(z/g)^k .
$$
For $z>g$ the right side is still nonnegative. For negative arguments the even Taylor polynomial dominates the positive exponential, and for positive arguments all its terms are positive. In the reference law $L_k(tz)\le e^{tz}+e^{-tz}$. Comparing coefficients therefore gives
$$
 \mathbb E[1_{Z\le g}e^{tZ}]\le K_n(t)= S_n(t)+\delta\sum_{j=0}^k(tR)^j/j!+ e^{tg} C .
$$
The program uses the full exponential for the sum when $tR\le k$ and $(k+1)$ times the last term otherwise. Apply the moment comparison to the polynomial, not to a law conditioned on passing the cap. Charge the prior digit density separately.

| $n$ | $m$ | $k$ | $-\log_2\delta$ | $10^6v$ | $g$ | Cap bits before density |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | 102 | 414 | 1,800 | 142,000 | 205 |
| 4 | 2 | 202 | 862 | 1,790 | 140,000 | 206 |
| 8 | 4 | 300 | 2,800 | 1,550 | 190,000 | 206 |

For $T_*$ use the joint last comparison in the observation table first. Its centered factor is at most
$$
 D\,[M_8(t)+2^{-4000}e^{8\cdot224\cdot1023t}]\,K_8(t).
$$
This leaves the actual row-8 marginal. For its three sets of products use Hölder with weights $a,a,1-2a$ and the corresponding observation in each expectation. The factor is
$$
 D\,K_2(t/a)^{2a}K_4(t/(1-2a))^{1-2a}.
$$
Together these give $I(t)$. The [standalone calculation](bounds.json) uses $a=0.37$, $t=427/10^6$, and a centered excess of 470,608. The additive exceptional mass is bounded by $2^{-220}+D(2C_2+C_4+C_8)$ before transfer.

## Weak partials at one common endpoint

Use the [earlier Fourier recurrence](../images/partial.md) on each of the disjoint T2 faces. At a regular endpoint the lane's chi-square divergence from uniform on $K$ equals the sum of squared nontrivial characteristic magnitudes. Unlike the earlier pointwise estimate, this uses all $d$ ratio rounds with no half-face Cauchy step. For the independent reference digits, each of 32 lanes has the same score up to translation. Its expectation over regular endpoints is bounded by
$$
 L_d=(Q-1)((Q-1)/(Q-2))^d M_{d,1}^{\rm rec},
$$
where the recurrence starts with 16 collision bits. If this score is at most $1/8$, independence of lanes at a fixed endpoint and Cauchy–Schwarz bound the ring moment by $(9/8)^{16}M_1(2s)^{1/2}$. The bad mass is at most $8L_d$. This suffices for the [joint response calculation](argument.md).

For the separate $T_*+P_*$ result we also use a weaker test. The common scale of each face includes at least one factor from a fixed axis. Conditional on the active axes and regularity, that factor is uniform in $K^*\setminus\{1\}$. For a physical scalar projection sum the lane's squared Fourier magnitudes over its $q-1$ nonzero scalar frequencies. A uniform nonzero scale spreads them across $K^*$. With regularity multiply the conditional bound by $(Q-1)/(Q-2)$. Equivalently integrate one fixed axis **without normalizing its regularity**. Its $Q-2$ allowed values have individual probability $1/Q$, so the bound with multiplier $(q-1)/(Q-1)$ holds for the joint regular event. A fixed nonzero coefficient functional is represented by trace pairing.

Use four coordinate functionals in the $K$ basis. Signs and translations preserve the magnitude, and for a sum of two independent such coordinates from different banks the other factor has magnitude at most one. If each scalar chi-square score is at most $1/(4(q-1))$, inversion bounds each scalar probability by $1.5/q$. Failure on regular endpoints costs at most $16(q-1)^2 L_d/(Q-1)$. The 16 pairs of lanes are independent in the reference law. Within each pair apply Hölder to the eight physical coordinates. The centered ring factor is at most $(3/2)^{16}M_1(8s)^{1/8}$. This argument permits arbitrary fixed shifts.

Row 9 uses its full nine-axis test and factor $(513/512)^{32}M_1(s)$. At a regular endpoint use strong tests where possible, then the scalar tests, then the deterministic 344,960 bound. With exactly one degenerate axis at least one side face survives with at least four free axes. The two faces have opposite fixed bits on common fixed axes. Select a surviving face by the degenerate coordinate and value alone. If its strong test fails, charge both side maxima. Two or more degeneracies and a failed full row-9 test are charged directly below $2^{-242}$.

The six [endpoint classes](bounds.json) record orders 1, 2 or 8 for the remaining partials and their unconditional mass bounds. If just one scalar test fails, the other may use the order-8 estimate even when it also passes the strong test, since this branch requires its own scalar test to pass. If both scalar tests fail, use the smaller individual bound. The double-maximum branch also includes the one-degeneracy case with a subsequent failed strong test. Endpoint probabilities never assume independence between rows.

Finally condition on the endpoint, apply Hölder between image and partial moments on the original measure, and use their respective observation trees. For partial weight $b$ the joint tilt is $(1-b)t$ and the partial tilt is $(1-b)t/b$. Multiply the class bound after evaluating these two factors. Pay the pre-candidate exceptions once and transfer by the prior tenth-moment bound. All six choices and the [rational calculations](certificate.py) are saved.
