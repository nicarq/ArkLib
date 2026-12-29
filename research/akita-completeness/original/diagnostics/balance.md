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
