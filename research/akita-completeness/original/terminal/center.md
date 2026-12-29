# Fluctuation of the actual Z₁ part of the X₂ screen

Use the weak lift of ../universal/suffix.md. Run center.py beside maskaverage.py and the other terminal scripts. For fixed input and ordinary point, condition on any passing root proposal satisfying the lift. The L1 masks here are prospective, with the stopped comparison below. There is no assumption on their supports, overlaps or phases. This is a written bound for the original honest experiment.

Let L, G=1.18125 and B=.000001759 be as in maskaverage.md. X₂ rows 0 through 11 each consist of 64 planes of 16 packed cells, using the three consecutive planes of each of 256 big response columns. Write U for the concatenation of L applied to their physical row means, treating the 36 planes of columns 129 through 140 as zero in this statistic only. Keep the divisor 1024 for all rows. The omission is confined to row 6. Under the strong lift below omit nothing.

We specify an early information set I and a center m(I). The comparison grid law ν is defined below. On each surviving I the conditional vector U−m(I) is subgaussian with proxy Σ satisfying

    ‖Σ‖ ≤ .002287,    tr Σ ≤ .045841.

The trace bound shown is for the weak lift. The strong version uses the same operator bound and multiplies the trace by 22/21. For any I-measurable vector y, on these leaves

    log Eν[exp(aG ‖U−m(I)+y‖²) | I] ≤ b + d ‖y‖².

    a       b weak      b strong      d
    1        .0545        .0571       1.188
    2        .1095        .1147       2.389
    3        .1652        .1730       3.603
    4        .2214        .2320       4.830
    6        .3358                   7.325
    8        .4528                   9.877

In particular the centered square admits unconditional Hölder with anything depending on later X₂, including the omitted columns. For example Eν[1_good F exp(G‖U−m‖²)]≤exp(.1095/2)(Eν F²)^(1/2) in the weak case. The same Hölder step can be taken on the original law using the centered marginal moment below with its density factor under the square root. No such F is frozen in the conditional estimate unless it is I-measurable. The actual conditional center, the omitted columns on the weak lift and the residual R of fullray.md still have to be handled separately. The deterministic predictor proxy.md is an alternative that does not require U for normalization.

## Comparison and information retained

Use the root comparison of ../universal/suffix.md for the prefix through big slot 255, D₀ and the formal B₀ readings. It permits B₀ to be replaced by independent uniforms on good leaves. The prefix and D₀ are independent of T₀ and the attainable upper product with z₀, and the root compression uses only this prefix and the B₀ and D₀ readings. The actual A₀ quotient touches only columns 129 through 140 of row 109 of X₁. No other X₁ cells used by U depend on this quotient. For the strong case require joint surjectivity on the far tail of T₀ and the D−1 upper product coordinates in the first test of ../rank/root.md. Conditional on T₀ the upper product is then uniform with final zero. The actual A₀ quotient, which is its negative translated by the formal mask products with T₀, can be observed instead and is independent of T₀. Thus all 256 columns can be used.

Use the stopped L1 comparison of ../../carry/argument.md and drop the passing indicator. On each scalar use the integer decomposition l,m,h with l,m in [−8,7] and z=l+16m+256h, extending h off the passing event. The stopped comparison costs at most 1.01. Substitute the centered 32-bit grid on the 1024·2048 independent T₀ words at density η^(2²¹)<1.05. Here η=2³²/p. This gives ν with both factors external. On the original reached law the good marginal moment of any nonnegative function of the indicated data is bounded by 1.05·1.01 times its ν integral. The omitted mass is the B₀ comparison failure of suffix.md plus the screen failure below, the latter <2⁻¹⁵⁴ including both factors. They are removed before unbounded estimates. The stronger comparison in complete.md already requires the same root comparison.

A centered grid word has ten independent balanced low digits in [−4,3]. Conditional on them the top is uniform on [−2,1] translated by 1 if the lower block is negative, since the grid is [−2³¹,2³¹). The sign is that of the highest nonzero low digit. For each word expose its highest nonzero low index J, using −1 if all vanish, and its sign when present. Given this information all remaining letters are independent. Below J the digits retain their full uniform law. At J the digit is uniform on the corresponding sign set. Above J the low digits are zero. The top has the stated translated law.

Take I to consist of these indices and signs, the prospective L1 masks, fixed root information, the first 32 big slots, D₀ and substituted B₀ and, only on the strong lift, the actual A₀ quotient. These data determine all X₁ entries in the used response columns other than T₀ digits. They need not determine the omitted entries. Define m(I) to be the mean of U over exactly the remaining independent letters. It can be computed from one scalar convolution per raw Z₁ site followed by the linear maps in U. No rank or earlier testing indicator is conditioned upon.

## Counting uniform taps

At a fixed Z₁ output scalar of column c consider just the 43 X₁ rows b=66,…,108. Each contributes 31 signed taps on distinct digit positions because expanded masks have stride 16. Its big slot contains eight consecutive 256-word planes starting at plane

    (8(256b+c−16768)) mod 11.

Split the list at its wrap into groups of planes of the same words. Each group touches 16 distinct words for the 128 possible shifts, with the same site modulo 16. Separate groups use distinct words, including across b. For each plane index p call the tap deficient if p≥J, which includes every top tap. This test depends on exposed information only.

For a>1 write d=1+.246(a−1). Conditional on the indices J, the moment of a to the number of deficient selected taps is at most d to the number of deficient candidate positions. Expand the product and apply the colex inclusion bound in ../l3/shape.md independently across rows. Averaging the indices, for a group g the contribution to the latter moment is

    (Σ_{j=−1}^9 Pr[J=j] d^(#{p∈g:p≥j}))^16,

where the probabilities have numerator 1 for −1 and 7·8^j otherwise over 8¹⁰. Multiply over groups. Use a=12/5 and threshold 514. The per-site price depends only on c modulo 11. Take the union over all 256·2048 scalar positions. The surviving leaves have at least 43·31−513=820 full independent digits at each output scalar.

## Scalar bound

Write f=a(l+.5)+b(m+.5) on one scalar. For indicators A,B,H of the low, middle and high roles take a=A−H/256, b=B−H/16. Then the sum of these roles differs from f+Hz/256 by a constant. Under the uniform residue law modulo 256 the centered digits are independent sums of fair signs of sizes 1/2,1,2,4. Thus f has uniform subgaussian proxy v=21.25(a²+b²). At frequency k=1,…,128 the actual residue characteristic has modulus at most

    pₖ = |cos(πk/256) cos(2πk/256) cos(4πk/256)|^820

from the independent full digits, uniformly in every translation. The script uses upper bounds .274, .0056, .000009 and .000000001 thereafter.

Write hₖ(u) for the uniform character expectation tilted by exp(uf) and normalized to mass one. By Fourier expansion and log(1+x)≤x,

    log E exp(u(f−Ef)) ≤ vu²/2 + 2 Σ_{k=1}^{128} pₖ |hₖ(u)−u hₖ′(0)|.

Indeed hₖ(0)=0 for nonzero k and the derivative gives the Fourier term subtracted by centering. Count the self-conjugate frequency twice for an upper bound. For every real tilt the independent bit variance of f is at most v. Differentiating twice gives the expectation of the character times the centered square minus the variance, so the modulus of the second derivative is at most 2v. This gives remainder at most vu².

For k=1 use the product over eight bits j=0,…,7 of cos θⱼ + i sin θⱼ tanh(u tⱼ), times a unit phase, where θⱼ=2^j π/256 and tⱼ is the corresponding signed digit weight. The centering of the two radix-16 digits amounts to a fixed phase. At j=7 the cosine vanishes. For the product of the other factors use derivative bound Σ_{j<7}|tⱼ| sin θⱼ and value at zero ∏_{j<7} cos θⱼ. Since |tanh z−z|≤z²/2 by integration of tanh², one may use remainder

    u² ( |t₇| Σ_{j<7}|tⱼ| sin θⱼ + (t₇²/2) ∏_{j<7} cos θⱼ ).

The centered raw z itself has proxy 44·31·21/4. For each c there are 44 T₀-fed rows, counting the partial rows, with independent letters given I. Each centered letter has the proxy 21/4 of a full uniform eight-letter alphabet, since the smaller consecutive uniform alphabets have no larger centered moment by the geometric series. Combine this raw contribution at scale H/256 with the preceding f by adding proxy square roots via Hölder. The script checks proxy below 61 for the sum of all three roles. For a cut at a row boundary, the two proxies for the separate role sets also sum to below 61, both for low versus middle-high and for low-middle versus high.

## Row average

Write A for packing and T=LA. A projection of U uses a coefficient vector Tᵀvᵣ/64 on each of the 64 planes in row r, repeated at the 16 cells with an additional divisor 16. Equivalently the coefficient of a physical cell is normalized by 1024. A scalar shared across two rows has directional proxy at most 61 times the sum of the two squared coefficients by Cauchy and the split bounds above. Each independent input letter is used in at most 31 scalar output sites. Generalized Hölder over the independent letters therefore costs factor 31 on the scalar proxy. This follows by integrating one letter at a time, using ordinary Hölder on its at most 31 incident factors with any missing factors equal to one.

Summing the 16 cell copies per plane gives a factor 16/1024². Thus one may take the diagonal blocks of Σ to be

    (31·61/(16·64²)) nᵣ TTᵀ,

with nᵣ the number of used big columns touching row r. This is 22 everywhere except 10 at r=6 on the weak version. From maskaverage.md the operator norm of TTᵀ is at most 16·128B. Its trace is at most 16·224B because AAᵀ is diagonal of trace 224 and every column of L has squared norm 16‖g‖². Apply Gaussian linearization with t=aG, bounding the log price by t(tr Σ+‖y‖²)/(1−2t‖Σ‖).

## Alternative with no T₀ disclosure or support test

In I do not expose J or signs of low digits. Call this information I₀ and set m₀=Eν[U | I₀]. In particular m₀ uses no T₀ digits. This is a different center from m(I). It is a function of the fixed root data, prospective L1 masks and the non-T₀ portion of X₁ in the used columns. It does not involve an extra random surrogate for the missing quotient. The following prices require only the original root comparison exception, with the same external factors 1.05 and 1.01. Run before.py with center.py.

    a        b weak       b strong      d
    1         .187         .196        1.204
    2         .380         .398        2.452
    3         .581         .608        3.749
    4         .790         .827        5.097
    6        1.233        1.291        7.959
    8        1.713        1.795       11.066

For the tap count, at each c at least 11 of rows 66 through 108 use eight consecutive planes wholly within the ten low planes. Each supplies 31 independent full letters at each scalar, independent of the other contributions there. Thus replace the power 820 by 341. There is no excluded mask. In the raw proxy use independent variables consisting of every low digit and an independent four-choice top before translation by the sign of the lower block. A low digit used directly changes the raw answer by at most 8 including the possible unit carry. For each top tap there are at most ten more low variables that can change the answer by 1, and one four-choice variable of range 3. By the bounded-differences conditional exponential inequality, summing squared ranges over four gives the proxy (64+10+9)·44·31/4. This follows by exposing independent variables in order and applying Hoeffding to each centered conditional expectation increment. The same character calculation as above now yields the common scalar price 103 including the splits.

Each low digit affects at most two planes, hence at most 62 scalar outputs. Substitute 62·103 for 31·61 in Σ above, giving norm ≤.007723 and trace ≤.154805 in the weak case. The same Gaussian calculation gives this second table. For comparison to any I₀-measurable vector w, set y=m₀−w. This concentrates the response part of the X₂ screen about its conditional prediction. It does not allow the omitted row 6 contribution to be frozen.
