# Energy with fresh inputs at every position

[Calculation](energy.py) · [Per-history bounds](results.jsonl) · [Rank law](rank.md)

## Which distribution is used

All bounds in this note condition on the earlier observations specified in the rank law. A rank failure costs $2^{-505}$. On the remaining event we use the independent B2 comparison and the uniform A3 images described there. In the reference digit measure the $145\cdot128=18560$ high scalars become independent eight-digit strings. Each logical digit is uniform on $[-8,7]$. For nonnegative quantities depending on these digits pay a factor at most $\delta=q/(q-99\cdot18560)$. Keep the shared L3 challenges across positions.

For the 29 active rows excluding 24 the 1,160 fresh digit vectors occupy 512 distinct positions, with 56 positions receiving one, 264 receiving two and 192 receiving three. Every vector appears once. The F spans at columns 80 through 143 and 208 through 239 of row 11 depend on the proposed B2 pair. Their possible energies use the same deterministic allowances as in the [two-layer calculation](../denseb/energy.md). The remaining H data come from the observed D2 values.

## The probability of selecting a proposal

For one fresh packed vector, the unweighted squared norm is the sum of 32 individual digit squares and 96 digit squares weighted by two. This follows by cancellation in $(a+b)^2+(b-a)^2$. Write $g(x)=\sum_{d=-8}^7 x^{d^2}$. For $n$ vectors at a position, its extra squared norm has probability generating polynomial
$$
  16^{-128n}g(x)^{32n}g(x^2)^{96n}.
$$
The [integer recurrence](squares.cpp) rounds probability masses down after each digit on a grid of $2^{-96}$. Subtracting their cumulative sums from one bounds the tails upward. The [independent check](tests.py) derives the exact coefficients by logarithmic differentiation. With $A=g(x)$, $B=g(x^2)$ and $G=A^{32n}B^{96n}$ it uses $AB\,xG'=(32n\,xA'B+96n\,xAB')G$. It checks every tail for $n=1,2,3$ against the exact integer count.

The [moment program](moments.cpp) stores four times the mean-vector energies. Divide by four, subtract $56n$ for the squared norm of the artificial mean $-1/2$ in each fresh vector and add at most 224 for the single possible F vector. Call this fixed upper contribution $c_j$. The [cubic hinge table](../joint/admission.md) gives a scaled upper price $r(e)$ for a position with energy at most $e$. One-proposal rejection is bounded by the sum of the 512 prices divided by 512. Round $c_j$ plus the fresh squared norm up to the next tabulated energy, starting at 26,000.

At each position stop at a ceiling where the probability of exceeding it is at most $2^{-42}$. The combined exception costs at most $512\cdot2^{-42}$. For the capped price $R_j$, bound $\mathbb E e^{3R_j}$ by the initial exponential value plus the sum of successive positive differences multiplied by the corresponding upper tail probabilities. The code uses an upward-rounded staircase throughout. Conditional on a proposed B2 pair these capped prices use disjoint independent digits in the reference measure. The product of the bounds is checked to be at most $\exp(3\cdot512r-20)$. Thus the mass where the original single-proposal rejection exceeds $r$ is at most $\delta(512\cdot 2^{-42}+e^{-20})$ within the rank comparison. Every reported case passes with $r\le0.600$.

At fixed S3 with rejection at most $r$, exhausting 4,096 attempts costs at most $2^{-512}$. For any nonnegative function of the selected candidate, summing first-hit probabilities bounds its unnormalized expectation by its one-draw expectation divided by $1-r$. Including the reference density, use $p=\delta/(1-r)$. This step does not treat the accepted signs as uniform.

## Raw energy and partial openings in the same inequality

Write $W$ for the weighted raw response energy at L3. Use $U,H$ for its two split planes, $T$ for the energy of the digits of the 96 new images and $P$ for the next 12 partials. The weights repeat $1,2,2,2$. On a selected response,
$$
 U+H+T\le X+cW,\qquad X=(1+12/1024)U+T,\quad c=12/(11\cdot1024).
$$
This follows from $1024H\le W+U+2\sqrt{WU}$ by Young's inequality. The remaining binary data cost at most 49,152.

For each fixed support tuple and proposed B2 pair, the [earlier Gram estimate](../denseb/energy.md#the-two-live-f-segments) gives conditional mean at most $h$. The sign variance bound averages the exact colex support pair inclusion probabilities. Use the same [Gram program](../denseb/bounds.py) for the off-diagonal estimate with no copied rows. Replace the trace variance by $1160\cdot31^2\cdot1352\cdot1513/4$. Denote the sum by $v$. Applying $(W-h)_+^2\le(W-\mathbb E[W\mid\text{supports},B_2])^2$ **in the reference measure**, then the first-hit estimate on the retained event, gives
$$
 \mathbb E[1_{\rm retained}(W-h)_+^2]\le p v .
$$
Equivalently one can first bound the selected moment by the one-draw moment and then use the reference estimate. This requires no bound on variations of the conditional means below $h$.

For the partials, use the [common endpoint argument](../law/next.md#all-partials-use-one-endpoint). The 768 coefficient tables from the six fixed rows are tested for affine dependence. The six moving rows have 120, 264, 256, 248, 232 and 40 fresh positions. Using 40 of them in each comparison charges at most $\delta 1536^2 q^2/16^{40}<2^{-74}$ for an exceptional affine relation. This test depends on S3 before selection.

On every passing input, let $m$ be the actual conditional mean of $P$ over its fresh nine-coordinate endpoint. With $a=2^{32}/q$, $V=141183/4$ and $\epsilon=8q^2/q^4$, pairwise Fourier comparison gives
$$
 m\le 12\cdot115248a+1,\qquad
 \operatorname{Var}(P\mid\text{earlier data})\le
 V_P=12\cdot416aV+(12\cdot224\cdot1026)^2\epsilon .
$$
The extra one in the mean covers $12\cdot224\cdot1026\epsilon$. Centering at the actual conditional mean cannot increase the second moment around the uniform field mean.

Retain the rank, histogram, affine and selection events, all independent of the *new endpoint* in the sense that they are measurable before its draw. The conditional expectation of $P-m$ is zero. Therefore
$$
 \mathbb E\left[1_{\rm retained}\left(c(W-h)_++P-m\right)^2\right]
 \le c^2 p v+V_P .
$$
The cross term vanishes even when the distribution of the partials depends on the witness. The partial variance incurs no selection multiplier. This replaces the earlier pair of separate raw and partial cutoffs.

## Completing the two-fold bound

Put $\mu_X=(1+12/1024)9805824+96\cdot115248a$. With $t=8/5$, $s=t/(38192(1+12/1024))$, and the [single-mask bound](../single/argument.md), use
$$
 f(t)=1+t(319/500)^{31}+v_1(e^t-1-t),\qquad v_1<0.004862.
$$
At fixed masks and proposed B2 pair the fresh digits are disjoint. Each of the 512 positions has an anchor, so all 512 factors use $f(t)$ without an uncovered-position charge. Integrate the image moment on passing rank before dropping the rank indicator. Its Bernstein variance is $96\cdot416a V$ and the weight-two positive radius is 2,052. Consequently the selected mass of $X>\mu_X+430000$ on the retained event is at most
$$
 p f(t)^{512}\exp\left(\frac{96\cdot416aV s^2}{2(1-2052s/3)}-430000 s\right).
$$
If this exception does not occur and L4 input energy exceeds 24,900,000, the preceding centered sum must exceed
$$
 g=24900000-49152-\mu_X-430000-ch-(12\cdot115248a+1).
$$
Its mass is at most $(c^2pv+V_P)/g^2$ for $g>0$. Finally the [existing L4 retry bound](../fullrank/retries.md) charges $\exp(-0.000163\cdot80000)$ on the remaining inputs, under the filtered sampler, covariance, pool and independent retry hypotheses there.

| Sufficient thresholds on earlier observations | Bound |
|---|---:|
| $h\le1,191,000,000$, $v\le201,000,000,000,000$, $r\le0.600$ | $g\ge784500$ |
| Centered raw and partial exception | 1,214 ppm |
| Response planes and image exception | 55 ppm |
| L4 retry exception | 3 ppm |
| Rank, histogram, affine and L3 exhaustion together | 1 ppm |

These rounded allowances imply at least **99.8727%** joint success on any observation class meeting the specified geometry and checks. The [nine calculations](results.jsonl) use the individual values before rounding. The working energy threshold is an analysis device. No challenge, retry limit or proof field is changed.
