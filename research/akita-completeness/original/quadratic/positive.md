# A conditional admission bound up to the mean energy threshold

Fix an actual physical source in the direct 30-variable fp32 row before trying its first nonce. All positions below include the scheduled zeros. The result applies to the existing one-group filter, caps, and 4,096 first-passing attempts. It is a written proof with rational certificates. The frequency of its hypotheses under the preceding folds is open.

## Tests and conclusion

Let d = 128, w = 31 and p = w/d. Write Lᵢ for the integer matrix stacking the negacyclic products by the source polynomials in row i. Put Eᵢ equal to the energy of row i, E = Σ Eᵢ and

    Hᵢⱼ = Lᵢᵀ Lⱼ                 for i ≠ j
    Hᵢᵢ = Lᵢᵀ Lᵢ − Eᵢ I
    fᵢⱼ = ‖Hᵢⱼ‖²_F
    tᵢⱼ = tr((Hᵢⱼ Hᵢⱼᵀ)²) / fᵢⱼ²   when fᵢⱼ > 0.

Put W = Σ_{i<j} fᵢⱼ and assume W > 0. Let eᵢⱼ = fᵢⱼ / W for unordered edges, h = max eᵢⱼ and g = maxᵢ Σ_{j≠i} eᵢⱼ. Set a = w(w−1)/(d(d−1)), V = 4p² W, r = 2a Σ fᵢᵢ / V. Use the following sufficient upper limits, including the L5 test below.

| Stage | E | r | h | g | t (all nonzero blocks) | Fourth moment K |
|---|---:|---:|---:|---:|---:|---:|
| L4 | 25,033,103 | .30 | .12 | .40 | .50 | 17 |
| L5 | 47,009,140 | .25 | .10 | .35 | .05 | 6.5 |
| T | 36,624,205 | .50 | .28 | .65 | .10 | 11 |

For each of these inputs a complete nonce attempt succeeds with probability **at least 1/40**. Thus exhaustion at that fixed history is below 2⁻¹⁴⁹. The energy limits are exactly ⌊S/31⌋. No averaging of the source over the planner's model is used. The L4 t test holds automatically. Negacyclic matrices diagonalize at the d odd roots of unity, paired by conjugation. This gives 1/d ≤ t ≤ 1/2 and ‖H‖²_op / f ≤ √(t/2). Any one history may pass a different admission test instead.

Use the inner shell I of [the stock filter](../../admissionlaw/orbit.md), with α = .65 of the full signed shell by [ShellBound.inner_mass](../../offset/minimal/ShellBound.lean). Conditional on a full pool the output masks are independent uniform on the rounded acceptance set. The [thin annulus estimate](../../proof.md) together with the [pool bound](../../admissionlaw/orbit.md) gives probability ≥ .9927 of a full pool with every mask in I. Conditional on this event they are independent uniform on I. The signed-shift and odd-substitution symmetries of I give zero means and exact covariance pI. Only global sign symmetry is needed for odd moments. All uses of independent coordinate signs below occur on the full shell before filtering.

## Fourth moment of the response

Let cᵢ be these independent inner masks. Write the centered response energy as

    Y = ‖Σ Lᵢ cᵢ‖² − 31E = X + D
    X = Σ_{i<j} Xᵢⱼ,       Xᵢⱼ = 2 cᵢᵀ Hᵢⱼ cⱼ
    D = Σ Dᵢ,            Dᵢ = cᵢᵀ Hᵢᵢ cᵢ.

Here EX = ED = 0, E X² = V and E XD = 0. Set rᵢ = 2a fᵢᵢ / V, sᵢ = E Dᵢ² / V and s = Σ sᵢ. Thus EY² = V(1+s). In the next calculations T denotes the upper limit on t in the row of the table. All formulas hold by continuity for zero blocks, or one may omit those terms.

### Within a row

Write aⱼ = (w)ⱼ/(d)ⱼ for falling factorial ratios, a = a₂, b = p−3a ≥ 0. On the full shell a zero-diagonal symmetric negacyclic block B gives

    E₀(cᵀBc)² = 2a f
    E₀(cᵀBc)⁴ = 12a₄(f²+4 tr B⁴) + 48(a₃−3a₄) f²/d
                  + 8(a−6a₃+9a₄) Σ Bᵢⱼ⁴.

Indeed write the quadratic form as twice the sum over distinct unordered edges. In the fourth power only one edge four times, two edges twice, and simple four-cycles survive. The sum of Bᵢⱼ²Bᵢₖ² over pairs of edges sharing one vertex is (f²/d−Σ Bᵢⱼ⁴)/2. The simple oriented cycle sum is tr B⁴−2f²/d+Σ Bᵢⱼ⁴. Each such product has inclusion probability aⱼ with j its number of vertices. This gives the displayed identity. Each row has squared norm f/d, hence Σ Bᵢⱼ⁴ ≤ f²/d. Both coefficients of the last two terms are positive here. Put

    M = [12a₄(1+4T) + (48(a₃−3a₄)+8(a−6a₃+9a₄))/d] / (4a²).

We have E Dᵢ⁴ ≤ M rᵢ² V²/α by nonnegative transfer. Independence and centering yield E D⁴/V² ≤ M r²/α + 3s².

### Interactions

For every nonzero off-diagonal block put B = H/√f. For an incident pair orient B from i to j, using Bᵀ when reversing orientation. Write Zᵢⱼ = cᵢᵀ B cⱼ / p. Thus Xᵢⱼ/√V = √eᵢⱼ Zᵢⱼ. Set

    U = 1 + 2a(T−1/d)/p²
    J = (3a U/p² + b/(p³d))/α²
    L = 3 max(U/α, 1+4T).

Conditional on cᵢ, the second moment of Zᵢⱼ is Q(cᵢ) = ‖Bᵀcᵢ‖²/p. In the full shell E₀Q = 1 and E₀(Q−1)² ≤ U−1 by the diagonal identity applied to BBᵀ−I/d. In particular EQ² ≤ U/α. For a full-shell linear form of coefficients v the fourth moment equals 3a‖v‖⁴ + b Σ vₖ⁴. Conditioning first on one row, and applying this formula again to each column of B, gives E₀ Zᵢⱼ⁴ ≤ 3a U/p² + b/(p³d), since 3a+b=p and each column has squared norm 1/d. Thus E Zᵢⱼ⁴ ≤ J.

Two distinct squared edges have mixed expectation at most U/α on sharing a vertex by Cauchy, and exactly one when disjoint. A simple four-cycle has expectation tr(B₁B₂B₃B₄), at most T in absolute value by applying Cauchy to the products in pairs and then to BᵀB and CCᵀ. Apply 2xy ≤ x²+y² to opposite edge products of √e. Each disjoint pair occurs in two cycles. Including the coefficient 24, the cycles thus add at most 24T times the sum of e e′ over unordered disjoint pairs. Consequently

    E X⁴/V² ≤ L + max(0,J−L) h.

### Mixed terms

The odd global sign of a degree-one incident row forces E XD³ = 0. In X²D² only identical X edges survive. For one endpoint i,

    E Zᵢⱼ² Dᵢ² / V ≤ sᵢ + √((U−1) M) rᵢ/α

by Cauchy on Q−1 and Dᵢ². For the two endpoints let Rᵢ = E[cᵢ cᵢᵀ Dᵢ]/√V. It is trace zero with zero diagonal by signed rotation and EDᵢ = 0. For any symmetric zero-diagonal matrix of Frobenius norm one the full-shell second moment of its quadratic form is 2a, by sign cancellation. Therefore ‖Rᵢ‖_F ≤ √(2a sᵢ/α) by Cauchy and duality. For the cross product use

    |E Zᵢⱼ² Dᵢ Dⱼ| / V = |tr(Bᵀ Rᵢ B Rⱼ)| / p² ≤ q √(sᵢ sⱼ)
    q = 2a √(T/2)/(α p²).

Summing the remaining independent D terms and using the degree bound,

    E X²D²/V² ≤ (1+qg)s + √((U−1)M) rg/α.

Only triangles in X³D survive. At a chosen endpoint i integrate the other two masks by covariance. The absolute contribution with normalized edges is at most

    |tr(B₁B₂B₃ Rᵢ)| / p ≤ √(2a sᵢ/α) T^(3/4) 2^(−1/4) / p.

Indeed ‖B₁B₂‖_F ≤ √T and ‖B₃‖_op ≤ (T/2)^(1/4). The sum of √sᵢ over the three endpoints is ≤ √(3s). The sum of √(e₁ e₂ e₃) over unordered triangles is ≤ √8/6, by taking one sixth the trace of the cube of the symmetric zero-diagonal matrix of entries √e and using its squared Frobenius norm two. Including all six orders, the term 4 E X³D/V² is at most C√s where

    C = 4 √(2a/α) T^(3/4) 2^(−1/4) √24 / p.

### Assembly and lower tail

Put A = L + max(0,J−L)h + M r²/α + 6√((U−1)M) rg/α and B = 6(1+qg). Then E Y⁴/V² ≤ A + B s + C√s + 3s². The rational checker verifies K ≥ max(A,B/2,3) and C² ≤ 4(K−A)(2K−B), hence E Y⁴ ≤ K(E Y²)².

For real x, 3x²−x⁴−2x = −x(x−1)²(x+2) ≤ 4.85·1{x≤0}. The global maximum at −(1+√3)/2 is (9+6√3)/4. Substitute x = Y√(3/(2K E Y²)) and take expectations to get

    Pr[‖Σ Lᵢ cᵢ‖² ≤ 31 E] ≥ 9/(4 · 4.85 · K).

The remaining range cost is subtracted before the pool and inner-shell factor .9927.

## Encoding costs

Use the full shell first. Transfer each union bound to the inner product law by dividing by α to the number of rows. We use the following elementary sampling inequality twice. For d nonnegative weights, the average product on a uniform w-subset is bounded by the w-th power of their mean. Averaging any two weights with the others fixed can only increase the elementary symmetric sum, since the coefficient of their product is nonnegative. Repeatedly average a maximum and a minimum. The decrease in the sum of squares is half their squared difference, so the spread tends to zero. This proves the inequality by continuity.

### L4

The [layout](../StockFold.lean) has 1,780 degree-128 main cells of packed base-32 digits, followed by 192 binary cells and padding. The pack map uses 32 single entries and 48 pairs, each pair contributing twice the input energy. Main cells have energy ≤ 224·16² and coefficients bounded by 32. Row eight is entirely binary or zero with cell energy ≤ 224. Each column energy e is at most H = 7·224·16² + 224 = 401,632.

Take u = 1.021. For a single scalar z in a given column, conditioning on the supports and averaging the signs gives a product of cosh(a log u) for the selected coefficients a. Within a row these weights are sampled without replacement, since the shifts and changes of sign just permute the absolute values. By the sampling inequality and the arithmetic-geometric mean inequality across all eight rows,

    E₀ u^z ≤ (1 + c e)^248,     c = ((u^32 + u^−32)/2 − 1)/(32²·8·128).

Here cosh(a log u)−1 ≤ (a/32)² (cosh(32 log u)−1) by the series with nonnegative coefficients. Bound this convex function of e by its secant on [0,H]. The sum of all e is E. The two failure endpoints and all 128 scalars in each column give total cost at most

    128 α^−8 (u^−2016 + u^−2081) [256 + ((1+cH)^248−1) E/H] < .000237.

### L5

For column j, row i and index k let the physical signed coefficient be aᵢⱼₖ. In addition to the table require

    Z = (1/128) Σⱼ ∏ᵢ [(1/128) Σₖ exp(7 aᵢⱼₖ²/75000)]^31 ≤ 210,000.

Fix the seven full-shell supports. Each response scalar is a Rademacher sum S with variance v equal to the sum of the selected coefficient squares. Take t = 1800. [PaperLib's Rademacher comparison](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/Concentration/RademacherComparison.lean#L1255) applies to the even sum of the two cubic hinges. Both laws are symmetric, so

    E (S−t)₊³ ≤ h(v) := E (G−t)₊³,     G ∼ N(0,v).

For v = 0 this vanishes. Otherwise use (u−c)² ≥ 0 with c = 300 in the Gaussian integral, then integrate u³ exp(−u(t+c)/v) over u ≥ 0. This gives

    h(v) ≤ [6 v^(7/2) / (√(2π) (t+c)⁴)] exp((c²−t²)/(2v)).

The logarithm of this expression is concave on v > 0. Its tangent at v₀ = 150,000 has slope λ = 7/75000. Exponentiating that tangent gives

    h(v) ≤ D exp(λv),     D = [6 v₀^(7/2) / (√(2π) 2100⁴)] exp(−24.5).

Average over the seven independent supports by the sampling inequality. For every shift the multiset of squared coefficients in each row is unchanged. Hence the average of E exp(λv) over columns is at most Z. Markov on the two hinges and a union over every scalar give the following cost, including transfer to I.

    128² α^−7 (216^−3 + 281^−3) D Z < .038.

This use of the Gaussian law is a proved inequality on signs conditional on fixed supports. It imposes no Gaussian distribution on the source, the filtered challenges or the recursive witness.

### Terminal

Each coefficient has magnitude at most 5·31·64 = 9,920. Write u = ⌊zigzag(z)/256⌋. Since 128u ≤ |z| and (u−2)(u−3) ≥ 0, 81920u ≤ z²+98304. The cap therefore gives at most 22,622 bytes of Rice payload, within 24,576. This deterministic part also appears as [payload_bytes](../../offset/minimal/Output.lean).

## Check

Run `python3 -I late.py` in this directory. It checks the rational inequalities, rounding each square root upwards. For Z on recorded sources, it bounds exp(x) for x < .4 by summing through degree 18 and bounding the rest with ratio x/20, then rounding upwards to multiples of 10⁻¹². It bounds exp(24.5) below by the degree-120 Taylor sum and uses π > 3.14. To include the empirical check, add `--runs DIR` with the directory from the [paired experiment](../paired/README.md). These are 24 paired measurements at a fixed request. The replay of those measurements earns no probability budget for exceptional histories.
