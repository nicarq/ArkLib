# A sign test for the unrestricted grouped L3 cost

Keep [the original experiment](../Challenge.lean). At an L2 output x,
write a for the first six fresh L3 masks, b for the remaining six,
N for the number of out-of-range response coordinates and M(a) for
its average over b. Write Q = Eₐ min(1,M(a)). The required fresh
estimate for [responsePrice](../OverflowLaw.lean) is

    ∀ f r, firstThree f r (40Q − 39)₊ ≤ 2.5792 × 2⁻¹³⁶.

The filter below is a test function in an expectation. It has no effect
on which nonces pass or on the law of the downstream histories.

## Removing the inner clipping operation

For any subset A of the first six masks put g = Pr(A) and
B(x) = E[1_A N]. For every x, including rank-deficient inputs,

    1 − Q = Eₐ (1 − M(a))₊ ≥ Eₐ 1_A(1 − M(a)) = g − B(x).

Thus the entire test reduces to a **sum of scalar joint probabilities**
Pr[A and overflow at i]. No independence of different coordinates is
needed. In particular, B ≤ g − 1/40 certifies zero grouped shortfall.
For the global bound one can keep the positive part of
1 − 40(g − B) capped at one, and take the minimum over tests at each x.
Using A equal to the full set recovers the marginal comparison.

### Choice of A

In the [physical layout](../columns.md) the response digit at row h and
column j has plane (j−h) mod 3, since 512 ≡ −1 modulo 3. Pair h with
h+3 for h=0,1,2. Within each pair and each of two index intervals require
the signed sum of the taps in the two masks to have absolute value at
most t. The intervals test the signs of large contributions shared
between rotations. The one-interval version is a control.

[The sampler](../StockSampler.lean) selects exactly 31 positions per
L3 row. There is no gain from a tail estimate for the number of nonzeros.
The IACR search led to [Lova, page 19](https://eprint.iacr.org/2024/1964.pdf#page=19)
for the contrasting variable-count calculation. [Akita, page 167](https://eprint.iacr.org/2026/1983.pdf#page=167)
discusses combining marginal bounds for completeness. Here every term
retains the same event A, which only depends on a.

For the simpler exact calculation take all six supports below 126.
This is the complete first colex interval of size C(126,31), wholly
inside the 98-bit rank range. Split at 63. Put

    w(k) = C(63,k) C(63,31−k) / 2⁹⁸,
    p(n,t) = 2⁻ⁿ ∑_{|2i−n|≤t} C(n,i).
    g = [∑_{k,l} w(k)w(l)p(k+l,t)p(62−k−l,t)]³.

The missing rank mass is excluded only from A. The true denominator
remains unchanged. The two halves use disjoint signs given their counts.
All six b rows still use the full colex prefix.

### Prototypes

Run `python3 -B diagnostics/balance.py` for the exact masses and add
`--groups 512` to repeat the seeded grouped experiment with the
[dense replay](dense.md). The score below is the sample average of
1_A(1−N) using 512 a draws with 16 b draws per a. It can be negative.

| Support | Interval widths | t | Exact g rounded down | Sample score |
| --- | --- | ---: | ---: | ---: |
| Full | 128 | 6 | .245136061 | −.80811 |
| Full | 64,64 | 6 | .188364263 | .14185 |
| Below 126 | 63,63 | 5 | .045153639 | .03247 |
| Below 126 | 63,63 | 6 | .088201303 | .06006 |
| Below 126 | 63,63 | 7 | .144637336 | .05420 |
| Below 126 | 63,63 | 8 | .207863090 | .03564 |

The full one-interval and two-interval controls use the actual prefix.
The mass calculation splits a partial colex interval at its last index.
These diagnostics favor the two-interval test. The complete 126-position
interval allows a symmetric recurrence for the conditional law. The
experiment does not certify any shortfall bound.

## A certified comparison on the same X₃

Run `python3 -B diagnostics/balance_bound.py` with a C++20 compiler and
128-bit integers. The [driver](balance_bound.py) rebuilds the seeded
witness through the original folds and checks its digest in [dense](dense.py).
With t = 6, the following enclosures include truncation and rounding.

| Quantity | Lower bound | Upper bound |
| --- | ---: | ---: |
| g | .088201303 | .088201304 |
| B | .052044835 | .052129284 |
| E N | 6.884952851 | 6.885037301 |

Hence 1−Q exceeds .03607. The grouped and true shortfalls both vanish on
this witness. The marginal price is one. This removes the need for a
marginal estimate **on the replay**. It gives no bound on the measure of
other outputs of the same request. This is a written calculation with
integer checks. The numerical computation has not been formalized in Lean.

### Characteristic functions

For one output coefficient Y use the pass interval [−528,495] modulo
2,048. Sign reversal preserves A, so the imaginary part of the gated
characteristic function vanishes. Pair opposite frequencies in the
finite Fourier expansion of the interval. The resulting periodic
overflow mass is

    g/2 − ∑_{h odd, 1≤h<1024} k(h) E[1_A cos(πhY/1024)],
    k(h) = (−1)^((h−1)/2) cos(33πh/2048) / (1024 sin(πh/2048)).

The interval has length 1,024 and center −33/2. Its nonzero even
frequencies vanish and the sine chord gives |k(h)| ≤ 1/h.

[The integer evaluator](balance.cpp) forms the negacyclic letter at tap
i of rotation r using sign − when r<i. For the 63 letters of a block let
u(k,j) denote the characteristic function for a uniform k-subset and fair
signs, including the indicator of j positive taps. At letter n with phase Z
the new value is

    (1−k/n)u(k,j) + k/(2n) [Z u(k−1,j−1) + conj(Z) u(k−1,j)].

This follows by conditioning on the last tap. Thus sorting within a
block preserves the answer. For two rows with counts k,l multiply their
arrays and keep terms with |2(j+j′)−k−l| ≤ t. The sum is real by sign
symmetry. Multiply the two interval answers with counts (k,l) and
(31−k,31−l) and weight by w(k)w(l). Multiply the three pair answers.

Each unrestricted row uses all 2⁹⁸ support ranks. Greedily split off
C(n,k) subsets below the largest possible n, force position n for
the remaining ranks and decrement k. This gives 30 complete intervals
down to C(4,2). With signs averaged, a tap contributes its cosine c.
The conditional mean product for a uniform k-subset of n positions
has update (1−k/n)u(k) + (k/n)c u(k−1). Combine the contributions in
reverse interval order, multiplying the accumulated remainder by
each forced cosine. Multiply these six row means into the first three
pair answers. The control calculation uses twelve unrestricted rows.

### Truncation

A true overflow that wraps into the periodic pass set has |Y| ≥ 1,520.
For r = 33/32 let a = (r¹⁶+r⁻¹⁶)/2−1. Each row has absolute letters
at most 16 and sum of squares at most 14,336, checked on the input.
The even power series of cosh gives (rᵛ+r⁻ᵛ)/2 ≤ 1 + a v²/256.
Drop A, enlarge the positive support sum to all 31-subsets, and apply
Maclaurin's inequality to their product mean. The two-sided bound is

    2 r^(−1520) [C(128,31)/2⁹⁸]¹² [1 + a·14336/(128·256)]³⁷² < 6·10⁻¹⁰.

For every omitted h the driver checks at least four unrestricted rows
per column. Each such row has characteristic modulus below 1/400.
If the average absolute cosine is at most .81, use Maclaurin again.
Otherwise require the absolute mean cosine to be at most .5. On each of
the first four complete intervals the unnormalized sum is the coefficient
of zᵏ in ∏(1+cᵢz), up to forced cosines of modulus at most one. For
|z|=1/3 use AM–GM on the squared moduli and |∑ᵢ₍ᵢ<ₙ₎ cᵢ| ≤ 64+128−n.
Cauchy's coefficient bound is then

    3ᵏ [1 + 2(64+128−n)/(3n) + 1/9]^⌈ⁿ/²⌉.

Divide the sum by 2⁹⁸ and add the residual support mass. Both tests
ignore the rotation since the whole-row cosines are permuted. Thus
the omitted contribution is at most ∑ 1/(h·400⁴) per coefficient.
The driver retains any frequency that fails this test.

### Arithmetic

All error units below are 1/D for D = 2⁵⁴. Integer square roots and
the half-angle identity enclose cosines at scale 2¹⁶⁰. Each phase
component has error at most two units and each Fourier coefficient
has error at most one. At fixed k the sum of the absolute exact block
entries is at most one. In this norm the error e in real units after
one letter is at most (1+3/D)e + (3+32·3)/D. Each complex update has
rounding error at most three units from a right shift and integer
division. After 63 updates the error is below 6,400 units. The pair
sum costs below 13,000 including its final shift. Combining the pair
sums costs below 27,000 including the 64 rounded weights and three
levels of product rounding. For an unrestricted row allow four units
per position and six more per interval for weights, forced cosines
and rounding, giving less than 16,000. The product of at most twelve
factors then costs below 330,000 units. The driver uses these bounds
at every retained frequency and checks the zero-frequency masses.

The largest 64-bit partial sums are bounded by 128 times a unit-modulus
quantity with the preceding errors, at scale D. Raw products and
weighted updates fit within 128 signed bits, even allowing 512 D².
The build enables signed overflow traps. The total error bound for
each reported expectation is below .0001.

Add `--compare` to recompute the other cutoffs. At t = 4,5,6,7,8 the
respective lower endpoints for g−B, rounded down in billionths, are
12,903,515, 26,554,452, 36,072,019, 22,314,895 and −39,685,765.
The t = 6 lower endpoint exceeds all four other upper endpoints. This
also illustrates the sampling error at t = 7 and 8 in the earlier table.
