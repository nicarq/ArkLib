# Four S3 rows including the compression suffix

Private research, 16 December 2026. This is a mathematical argument with checked finite lemmas and arithmetic. It addresses a restricted case of [Akita, Appendix K](../refs/akita.pdf#page=169). It leaves the public parameters and the [73,231-byte profile](../refs.md) unchanged.

## Statement

Use the fixed [honest input family](../placement/argument.md#honest-inputs) and [probability model](../carry/argument.md). These are the direct one-group, one-chunk, 30-variable fp32 dense schedule, zero ordinary point and 56 signed entries at prescribed positions, each with 306 possible block choices. This includes examples of each component rank 1 through 56. Draw the flat shared setup once under the independent ideal scalar law. Use fresh ideal oracle answers for distinct labels, the actual early selection and at most 4,096 L3 candidates. The proof gives no statistical assertion for a single deployed seed.

Number from zero. Let $U$ be the low plane energy of the entire selected response. For S3 row $i$ let $T_i$ count the digit energy of its eight inner A3 images, and $P_i$ that of its one partial opening at the common endpoint. All energies include the trace weights. Put
$$
 X=U+\sum_{i=8}^{11}(T_i+P_i).
$$
The following bounds include the probability of reaching the step. There is no normalization by the probability that a response was selected.

| Event with a selected L3 response | Upper bound on its joint mass |
|---|---:|
| $X>15,260,000$ | $2^{-172}$ |
| $X>15,220,000$ and S3 passes the [histogram test](../joint/admission.md) | $2^{-172}$ |

The [certificate](bounds.json) reports 194,678 and 140,668 millionths of $2^{-170}$ respectively. These are energy bounds. For a retry guarantee see [the conditions still needed](eight.md).

## Why the last row differs

Use the [compression geometry](../compression/argument.md#data-and-order), the [actual mapping of the spans](../independent/sources/akita-params/src/witness/tail.rs#L442) and [negative binary order](../independent/sources/akita-params/src/compression.rs#L420). In units of degree-128 polynomials the row is

| Columns | Source |
|---|---|
| 0–79 | Eight planes each of T2 outputs 290–299 |
| 80–143 | Negative bits of the two raw B2 outputs |
| 144–207 | First H input, fixed by the earlier D2 observation |
| 208–239 | Negative bits of the first F image of the 80–143 segment |
| 240–271 | Second H input, fixed by D2 and the setup |
| 272–511 | Zero |

Run the two [earlier observable replacements](../trio/argument.md#the-order-of-integration) in order. First replace the B2 pair by independent $Y'$ preserving S3 and the next products in joint law on passing fibers. Then replace four T9 outputs by independent uniforms on the smaller observation tree. Drop the corresponding indicators by domination after charging the exceptions. Only now return to the original tape in the auxiliary experiment for all unreplaced observations. All new tests refer to this experiment.

Let $q=2^{32}-99$, $R=\mathbb F_q[X]/(X^{128}+1)$, $K=\mathbb F_{q^4}$ and $Q=q^4$. The two raw uniform polynomials yield an injective encoding by 8,192 negative bits. For any nonnegative integrand its law costs at most $D=(2^{32}/q)^{256}<1.001$ relative to independent fair bits $B$. Extend the first compression map to every bit string by the same linear product and apply canonical encoding to its output. This comparison includes all strings for bounding a sum. It does not change the protocol. Crucially the second F segment is a deterministic function of the first.

We will allow the [weaker 240-coordinate hypothesis](condition.md) throughout. Write $I$ for its fixed set of at most 16 exceptions and $B$ for the fresh bits only. For the stated family $I$ is empty.

## Images in pairs

For a fixed pair of A3 rows, the part varying with $B$ has form
$$
 H_A(B)+J_A(\operatorname{bits}(F_A(B))).
$$
Here $H_A$ denotes the direct A3 taps and is unrelated to the H compression chain. The seed of $F_A$ occupies [0,64) in the shared array. The direct taps for output $j$ are $512j+[80,144)$, disjoint from that seed and from every $512k+[208,240)$ used by the second term. The part omitted from the display may depend on the entire setup but must be constant as $B$ varies.

Fix an assignment to all exceptional coordinates. For distinct fresh bit strings a nonzero direct packed difference is a unit. The [trace packing](../independent/sources/akita-types/src/field_reduction.rs#L185) is invertible, and differences are short. In each CRT component, a vanishing pair $a\pm ib$ with $i^2=-1$ forces $a^2+b^2=0$ over the integers since $2\cdot32^2<q$. The raw negative bits used by $F_A$ have the same unit property. In the seed marginal fix just F and J taps. For a fixed pair of different strings the direct difference is uniform over $R^2$ from one independent tap in each row. The second term adds a fixed difference. This proves collision probability $q^{-j}$ for any $j$ distinct projected coordinates. It needs uniform differences against every shift. The argument never conditions the bit distribution on the value of its first image.

Apply the [sampled projection comparison](../trio/images.md#small-projections-suffice-for-a-moment). Each normalized moment of order $j$ has mean error at most $2^{16j-3840}$ over the seed, uniformly in translations, for each fixed assignment. The second F encoding is nonlinear in the first image, so take a union over all at most $2^{512}$ assignments before allowing any tape dependence of the exceptional values. Markov over orders 1 to 156 gives error at most $2^{-560}$ each except on seed mass at most $156\cdot2^{-3840+16\cdot156+560+512}<2^{-264}$. Use the average over the sampled coordinate lists for each order. No maximum over all projections is asserted. The [updated capped moments](arithmetic.md) handle the two-output comparisons.

## Partial opening with reuse of the first compression image

Fix a fresh endpoint $\rho\in K^9$ independent of the seed and bits. Split the 16 lane pairs into two halves by their residues modulo 16, first 0–7 then 8–15. The two banks of a lane pair occupy the same residue in the physical array. Each half contains 64 physical scalars with total weight 112. Let $L_\rho(B)$ be the projection onto one half of the partial from the fresh direct bit positions only, before adding any offset. It depends on no setup tap. The full answer in that half is
$$
 L_\rho(B)+b(A,\text{earlier data})+G_\rho(F_A(B)).
$$
Here $F_A$ acts only on fresh bits. The known contribution of the exceptional coordinates inside the first image is included as a fixed translation of the argument of $G_\rho$. It may depend on the seed. The shift $b$ can use the same setup. It is fixed when $B$ varies.

For this fixed endpoint let $p_a(l,y)$ denote the joint probability of $(L_\rho,F_a)$ on fair bits at seed $a$, and $m(l)$ the law of $L_\rho$. Write $N=2^{32(256-|I|)}\ge2^{7680}$ and $M=q^{128}$. In the collision sum, distinct strings with matching $L_\rho$ collide under $F_a$ with probability exactly $1/M$ in the seed marginal. Identical strings have probability $1/N$. Therefore
$$
 \mathbb E_a\sum_{l,y}p_a(l,y)^2
 \le M^{-1}\sum_l m(l)^2+1/N,\qquad
 \mathbb E_a\sum_{l,y}|p_a(l,y)-m(l)/M|
 \le\sqrt{q^{64}M/N}\le2^{-768}.
$$
The second step is [finite Cauchy–Schwarz](Suffix.lean) after subtracting the fiber means. This uses the actual range $M$, without replacing its collision probability by $2^{-4096}$. Except on mass at most $2^{-268}$ per half in the joint seed and endpoint marginal, the absolute sum is at most $2^{-500}$. The bound is uniform in all remaining shifts. Consequently in a half-moment calculation the second F input can be generated from an auxiliary independent uniform ring, with additive error at most $2^{-500}$ times the maximum integrand. Its digits do not have to be independent. We make this replacement separately for each half inside its own moment. The two halves need no joint replacement.

## Mixing the direct bits at one common endpoint

At an endpoint with no coordinate 0 or 1, the 64 positions are four 16-position faces numbered 5, 6, 7, 8 above the low four bits. Within each lane keep the same three fresh negative bits per vector, with collision probability $2^{-3}$. Any additional fresh bit multiplies the squared characteristic magnitude by a factor at most one. A lane's chi-square divergence from uniform is the sum over nonzero additive frequencies of the product of the 64 squared Fourier magnitudes. This follows by Parseval. Four possible choices of the omitted basis coordinate cover every lane.

Write $r_j=\rho_j/(1-\rho_j)$ on the higher axes, indexed from zero there. Reindex the frequencies by the common factor of face 7. The other three face factors become
$$
 1/r_1,\quad 1/r_0,\quad r_3/(r_0r_1r_2).
$$
The original ratios omit $-1$. Enlarge to independent uniform nonzero ratios at cost at most $((Q-1)/(Q-2))^9$ in the nonnegative sum. In that reference experiment, for fixed $r_2$ the three displayed ratios are jointly uniform by solving for $r_0,r_1,r_3$. The [finite-field identity](Suffix.lean) gives the inverse. This joint uniformity can fail before enlargement.

Condition on the four low ratios. Write $Z$ for the mean over nonzero frequencies of the product on one face. Averaging the other three dilations and summing the base frequency gives exactly $(Q-1)Z^4$. The [Gauss sum recurrence](../images/partial.md#a-mixing-lemma-with-distinct-input-laws) applies to $Z$ with 3 collision bits and 4 rounds. Thus the expected sum of the four scores on regular endpoints is bounded by
$$
 S=4(Q-1)((Q-1)/(Q-2))^9 M_{4,4}^{\rm rec}.
$$
Use the same four tests for all lanes. Conditional on a fixed endpoint the fair input lies in independent lanes. This permits a product inside each half after the mixing test.

* If every score is at most $1/256$, the product of the 16 lane densities has squared norm at most $(257/256)^{16}$. Cauchy–Schwarz gives the first half bound in [the arithmetic](arithmetic.md). The failing mass is below $2^{-53}$.
* If this fails, use the [scalar projection test](../trio/images.md#weak-partials-at-one-common-endpoint). The highest position bit is zero on all four faces. Its multiplier $1-\rho_8$ supplies the common scale independently of the scale-free score. For any of the four nonzero trace functionals the $q-1$ scalar frequencies average to a fraction $(q-1)/(Q-1)$ of the lane score, bounding the unnormalized regular event. Requiring each scalar chi-square score at most $1/(64^2(q-1))$ costs at most $4\cdot64^2(q-1)^2 S/(Q-1)<2^{-111}$ in failure mass. Inversion gives pointwise density at most $65/64$. A physical scalar can mix two independent lane coordinates, and convolution preserves the bound. Within a pair use Hölder on its eight physical scalars. Across pairs use independence at fixed endpoint.
* If both tests fail, charge 344,960. Degeneracies use a separate bound in [the arithmetic](arithmetic.md).

The projection argument can be used in other families whenever the same independent substitution and observable geometry hold. Merely bounding the entropy of a bit string that can depend on the setup is insufficient. Taking the projection itself to reveal the hash is a simple obstruction outside the hypotheses.
