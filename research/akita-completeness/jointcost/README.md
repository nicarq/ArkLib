# The actual pooled response for the four-shift example

For the [fixed signed input with four shifts and the zero ordinary query](../middlecost/openings.md#exact-input), the [original pooled response](../residualrank/response.md) on the honest ideal shared setup satisfies
$$
                \boxed{\mathbb E[1_{R_2} D]\le 2515\cdot10^{-9}.}
$$
There is no remaining high-digit or image-dependent **response** price in this bound. The other two terms of [the joint estimate](../interiors/price.md) are separate. In this example the estimate gives
$$
  \Pr[H_3]\le0.003902341+\mathcal L_T+\Delta_{104}.
$$
The two image terms have 97,659 ppb of room under the 0.004 diagnostic. This is one example on the unchanged 73,231-byte plan. It does not give a uniform bound over roots and queries.

## From the actual raw proposal to a fourth norm

Use $S,\alpha,\beta_0,\gamma,g,V,W_j,P,D$ from [the response definition](../residualrank/response.md), and $m_i,p_i,c_i,C,w_i$ from [the high-digit tariff](../highcost/high.md#exact-replacement). The four bands have sizes $80,160,32,240$. The m in a subscript on a norm denotes the one raw proposal at the prefix. All passes, stops and caps in P and D have their original definitions.

Outside [the opening exception](normals.md), the early rank exception and [the parity exception](masks.md#restoring-the-parity-savings), work on G of [the mask comparison](masks.md). For a column in band i set
$$
  k=L+M+H-19264+O,\qquad T=Y+A+B+J+O,\qquad M_*=\|T\|_{4,m}.
$$
On any pass $k\le h+T$ by that comparison. Here $296\le h\le1557$ uses the original high center. With the binary cap taken first, the energy on a pass is at most $s_j+c_i+k$ with actual image sum $s_j$. In particular $k\le2\cdot19040+28672+9520=76272$. Use the original ascending tariff through this upper shift. All positive values of $w_i(k)$ have $k\ge3173$. Write
$$
      R_i(h)=\max_{1\le k\le76272,\ w_i(k)>0}
           \frac{(w_i(k)/\beta_0)^{1/4}}{k-h}.
$$
If the excess is positive then $0<k-h\le T$. Consequently, for each actual column price $C_j$,
$$
  1_{\rm pass}(C_j-\alpha W_j)_+
      \le W_j w_i(k)1_{\rm pass}
      \le \beta_0 W_j\, R_i(h)^4 T^4 .
$$
The last expression is nonnegative even on stops, using the raw extensions in [the mask proof](masks.md). Keep $P=0$ on disabled prefixes. Otherwise $P\le1_{\rm pass}\sum_j(C_j-\alpha W_j)_+$. Taking the raw mean, subtracting $\beta_0 V$ and using $V=\sum_j W_j$ gives
$$
  1_G D\le\frac{5\gamma\beta_0}{g}
         \sum_j m_i p_i(14336)\left((1_G M_*)^4 R_i(296+1_G(h-296))^4-1\right)_+.
$$
This uses the upper bound on $W_j$ only after taking each positive part. No expectation over fresh image inputs is taken. The response bound $D\le5\gamma S/g$ suffices on all three exceptional sets.

## Comparing the two prefix variables

Use $X=1_G M_*$ and $Z=1_G(h-296)$. Their upper means on arbitrary events of mass p are [the combined norm](masks.md#the-combined-norm-at-a-reached-event) and $h_p-296$ of [the energy estimate](energy.md). Both are evaluated on the specified 481-point grid. Their deterministic caps are 41000 and 1261. Indeed $Y+J$ extends the two deviation sums with absolute value at most 38080, the whole centered high form has fourth norm at most $2\cdot1057$ by [the full trace bound](../highcost/high.md#the-high-center-and-its-conditional-fourth-moment), and the opening has fourth norm at most 523.

Here is an explicit way to use upper means without treating them as pointwise restrictions. For either variable let $m(p)$ be the upper mean on a set of mass p. Its decreasing arrangement maximizes the integral over each such set.

1. Start a step function on the interval of length $2^{-60}$ with the deterministic cap. Continue in order of increasing probability. For each adjacent $q<p$ append a constant step of length $p-q$ that makes the integral through p at least $p\,m(q)$. Use zero if the previous steps already cover it. Round the height upward at $10^{-4}$ and check the deterministic cap.
2. Sort these steps in decreasing height, retaining their lengths. This only increases the integral on each initial segment. At every $q\le t\le p$ the mean of the sorted steps through t is at least their mean through p and therefore at least $m(q)$. The decreasing arrangement of the real variable has mean through t at most $m(q)$. The initial cap covers the first interval.

Call the resulting two sorted lists $X',Z'$. Their integrals dominate those of the decreasing arrangements at **every** initial segment. The values of $X'$ and $Z'$ may come from different events.

For $F(u,v)=((uR_i(296+v))^4-1)_+$, first sort X and Z separately and pair values of the same rank. The sum can only increase by [the two-position inequality](Majorization.lean) `AkitaMajorization.exchange`, since both $u^4$ and $R_i(296+v)^4$ are increasing. Next replace the sorted X by $X'$ and the sorted Z by $Z'$. Each replacement increases the sum weakly. For X this is the positive-part fourth-power comparison with a decreasing nonnegative coefficient. For Z, the maximum of positive multiples of $1/(k-296-v)$ has an increasing nonnegative supporting slope, using the same branch at equal v. Summation by parts first transfers its prefix sums. Apply the fourth-power comparison again with $X'^4$ as coefficient.

[The finite theorem](Tariff.lean) `AkitaMajorization.sum_tariff_excess` proves this second step including the maximum over all k. Use the shifts k of positive tariff value as indices, with $k-296$ and $(w_i(k)/\beta_0)^{1/4}$ as its two inputs. Represent all rational probability masses on a common equal-weight refinement. This is possible since the ideal setup and bounded draws have finite rational laws and the step lengths are rational. The Lean theorem assumes the two prefix dominations. The probabilistic derivations of these hypotheses are written arguments.

## Arithmetic and replay

[The program](pair.py) rounds each coefficient of $R_i$ upward at $10^{-8}$ and computes a lower bound on its reciprocal at each of twenty h values. Indeed the reciprocal is a minimum of affine functions so the chords between those lower bounds are lower bounds throughout. Use those chords to evaluate an upper bound on $F(X',Z')$ on the common refinement of the two lists. Round each positive excess upward at $10^{-12}$.

| Band | Columns | Fee rounded up separately in ppb |
|---:|---:|---:|
| 0 | 80 | 555 |
| 1 | 160 | 178 |
| 2 | 32 | 270 |
| 3 | 240 | 1,508 |

Sum the rational costs **before** final rounding. The [replay](pair.log) gives 2,509 ppb including the parity and early exceptions. The [short-equation test](normals.md) adds 6 ppb. No earlier partial response fee is added to this result.

Run `bash check.sh` in this directory. [The independent controls](verify_pair.py) scan the original price steps in reverse order of the two loops. They check all 80 knot bounds and reject a relative increase of one part in 100,000 in each. They also check the power recurrence, parity distribution, all 512 placements and 16,354 prefix inequalities, then integrate the common refinement in the opposite direction. The [middle](../middlecost/README.md), [earlier energy](../earlierenergy/earlier.md#reproduction) and [high](../highcost/high.md) replays check inputs independently. For the Lean checks use Lean 4.36.0 and Mathlib from the pinned checkout. Compile `Majorization.lean` then `Tariff.lean` and their two audits. The counted results use written estimates and exact inequalities with directed rounding.
