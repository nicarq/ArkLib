# Simultaneous bounds on the high planes of a tile

For any fixed input and ordinary query, stop after the first two fresh successes. Conditional on that entire prefix, the next 30 masks have the original prospective law. No uniformity or rank of X₂ is assumed. In each of the 64 tiles of eight physical columns, select any subset S. Take exactly the pairs whose high planes land in S using [the proved addresses](../columns.md). For physical column j these are the cells p and p+512 where p=171(j−2) mod 512.

This result replaces separate high-cell hypotheses by one **calculation from X₂**. Simultaneously in all 64·255 nonempty cases, with common failure below 2⁻¹⁴⁷, the weighted raw square sum of the selected pairs is bounded by Q(S), and on L2 admission their packed high energy is bounded by H(S). The empty-set bounds are zero. The [power tests](setscharge.md) and [signed test](weighted40.md) use these subset bounds without needing joint independence. The remaining hypotheses there are open. Neither of the two quantities here is assumed numerically small for arbitrary prefixes.

## Quadratic estimate

Let R be the real linear response operator from 30 length-128 masks ξ to the selected integer responses scaled by √wᵢ, with w=1,2,2,2 repeated. Use [highpair](highpair.md) and [sharpone](sharpone.md), including their proofs of the colex bound and variance proxy v=.266 for all linear forms in ξ. Write G=RRᵀ, T=tr G, take L≥1 bounding the largest eigenvalue, and let W bound tr G². The trace is exactly 224 times the sum of squared norms of all selected input polynomials over the 30 rows. All of T,L,W depend only on X₂ and S.

For 0<s<1, use the independent Gaussian integral of highpair and

    −log(1−s x) ≤ s x + b x²,   0≤x≤1,   b≥−log(1−s)−s.

Indeed all powers from the second onward have nonnegative coefficients and xʲ≤x² for j≥2. The log moment of exp(s‖Rξ‖²/(2vL)) is at most (s T/L+b W/L²)/2. Since 322 log 2<224 a valid Q at error 2⁻¹⁶¹ is

    floor(v (sT+224L+b ceil(W/L)) / s).

Take the best deterministic choice in the table of [tilegram.cpp](tilegram.cpp). There is a single probability bound for this choice. For zero T take Q=0. Using the scalar chords of highpair, with aⱼ=(256j−136)² and h=|S|, take

    H = min(28672h, min_{1≤j≤7} 448h j² + (2j+1)(Q−448h aⱼ)/(aⱼ₊₁−aⱼ)).

Round each rational correction towards zero before taking the minimum, which gives an integer upper bound by integrality of the event statistic even for a negative correction. Set H=0 when T=0. Once all these inequalities hold, both Q and H can be decreased separately by taking any disjoint partition of S and summing the corresponding bounds.

## Fourier bounds

At a negacyclic frequency k, form the matrix Fₖ of the evaluations of the selected input polynomials, one row per selected response cell and one column per input row. There are two response cells per selected pair. Use zeros for padded coefficients. For Aₖ=FₖFₖ* the same trace comparison as in sharpone gives

    W = min(LT, (13/4) Σₖ Σᵢⱼ |Aₖ[i,j]|²).

The inner indices are restricted to the selected cells. Both terms remain valid separately with upper bounds on the squared entries.

Use the Schur bound in sharpone on the 16-row tile operator, replacing at each frequency the Gram by a scalar upper bound on its largest eigenvalue times the identity. The same reduction to quartets is valid since the weight operator is the identical diagonal on every cell. Conjugation k↦127−k maps any quartet omitted in [0,16) to one that was checked. This L covers all principal submatrices. Alternatively use the sum of the selected two-row bounds of sharpone, since for each mask vector the squared norms add. Use the smaller bound, at least one.

## Integer certificate

The [same trigonometric projections](wave128.hpp) as sharpone have per-component error ≤1/32. The Euclidean norm of one 30-entry complex error row is at most √60/32<1/4, and the spectral error in the whole 16-row matrix is at most one. Let C be its approximate Gram with each real and imaginary part truncated towards zero to an integer. Then

* An entry of the true Gram has absolute value at most ⌈|Cᵢⱼ|⌉+3+⌈(dᵢ+dⱼ)/4⌉, where dᵢ=⌈√(Cᵢᵢ+1)⌉. Expand the inner product, using the row norm bound and allowing √2 for truncation. This gives the squared entry estimates for W, counted twice for conjugate roots.
* The spectral error of the entry truncation alone is at most 32 by the Frobenius norm. Given B bounding ‖C‖, the true doubled eigenvalue is therefore at most 2(B+32+2⌈√(B+32)⌉+1), by the spectral error of the projection.

To obtain B on a Hermitian integer matrix, a row-sum bound using |Re|+|Im| works. For any positive power of two D form the entrywise truncation of C²/D. If its norm is at most b, then ‖C‖²≤D(b+32). Apply this recursively three times, keeping the smaller bound at each step. The square roots are checked by squaring integers on both sides. The initial components of C have magnitude at most 60·2048²<2²⁸, so the signed 64-bit square entries sum at most 32·(60·2048²)²<2⁶³ in absolute value. The divisor chosen using the row bound s makes subsequent components at most 2²⁶ since each component of C² is bounded by s². Large products in the final calculation use signed 128-bit integers.

## Reproduction

Use assertions, [the root table](../Roots.lean), and the executable of [open8](open8.md).

    c++ -std=c++20 -Wall -Wextra -Werror -O3 -ftrapv tilegram.cpp -o /tmp/tilegram
    c++ -std=c++20 -Wall -Wextra -Werror -O3 -ftrapv open8.cpp -o /tmp/open8
    python3 -B tilegram.py ../Roots.lean /tmp/tilegram /tmp/open8 /tmp/tilegram.jsonl /path/to/runs ...
    python3 -B setscharge.py /tmp/tilegram.jsonl
    python3 -B weighted40.py /tmp/tilegram.jsonl

The arithmetic checks run without arguments. On the 142 saved records the largest average of the full-tile H divided by eight was 1237.5 per pair. This is a check of the estimates on the records and gives no bound for unmeasured inputs.
