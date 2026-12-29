# More sources at the same norm caps

The two refinements below use the actual mask law and notation of [the conditional admission proof](positive.md). They preserve its 1/40 per-attempt lower bound. The first widens the tests at the mean. The second handles a small energy excess at fixed shape. The hypotheses are alternatives. Either one suffices at each reached state. Neither test is added to the prover or verifier.

## Separating incident and disjoint pairs

Normalize X and D in that proof by dividing by √V. Write m for the number of rows and T for the block limit. For Q = ‖Bᵀc‖²/p the inner covariance gives E Q = 1. Transfer the centered square, giving

    v = (U−1)/α,     E(Q−1)² ≤ v,     E Q² ≤ 1+v.

Condition on the first row of Zᵢⱼ, and transfer only the second row to bound its fourth moment by the linear-form formula. The first term uses E Q² directly. Transfer the coordinate fourth powers of Bᵀc in the second term just as before. Thus

    E Zᵢⱼ⁴ ≤ J* = 3a(1+v)/(αp²) + b/(α²p³d).

For dᵢ = Σⱼ eᵢⱼ, put P = Σ_{i<j} eᵢⱼ² ≤ h and R = Σᵢ dᵢ² ≥ 4/m, since Σdᵢ = 2. The sum of e e′ over distinct unordered incident pairs is R/2−P, over disjoint pairs it is (1−R+P)/2. Incident mixed squares cost ≤ 1+v. Keeping the disjoint square and four-cycle bounds as before gives

    E X⁴ ≤ 3+12T+(J*−3−6v+12T)P+(3v−12T)R
          ≤ F = 3+12T+max(0,J*−3−6v+12T)h+(3v−12T)4/m.

The coefficient on R is negative at every setting below.

For triangles, let N be symmetric, zero on the diagonal and √eᵢⱼ elsewhere. The triangle weight sum incident to i is (N³)ᵢᵢ/2. By Cauchy on the ordered pairs (j,k) of distinct other vertices,

    (N³)ᵢᵢ² ≤ (Σ eᵢⱼ eᵢₖ) (Σ eⱼₖ) ≤ 2 dᵢ² (1−dᵢ).

The sum over i is ≤ 4l(1−l) with l = min(g,1/2). Use Cauchy on Σᵢ √sᵢ (N³)ᵢᵢ. In the original expansion, six orders and the factor four contribute 12 after division by two. Thus the same discriminant test applies with

    A = F + M r²/α + 6√(vM/α) rg
    B = 6(1+qg)
    C² = 144 [2a T √(T/2)/(αp²)] · 4l(1−l).

### Broader test at E ≤ ⌊S/31⌋

| Stage | r | h | g | T | K | Range cost below | Full success above |
|---|---:|---:|---:|---:|---:|---:|---:|
| L4 | .40 | .15 | .50 | .50 | 17.5 | .000237 | .02608 |
| L5 | .30 | .15 | .45 | .10 | 6.5 | .044425 | .02675 |
| Terminal | .60 | .40 | .70 | .20 | 15 | none | .03070 |

The L5 test allows Z ≤ 250,000. W > 0 is still required.

### Allowing a small excess

Use the initial limits on r, h, g, T, W and L5 Z from [positive.md](positive.md). Replace the mean test with 31E−S ≤ δ√V. Standardize the centered response as z = (‖Σ Lᵢ cᵢ‖²−31E)/√(V(1+s)). Then z ≤ −δ implies passage of the energy check. For j > δ use the polynomial

    P(z) = −(z+δ)(z−j)²(z+2j−δ).

On its positive interval write −z = j+(j−δ)t with |t| ≤ 1. Then

    P(z) = (j−δ)²(1−t²)(2j+(j−δ)t)² ≤ 4.849 j²(j−δ)²

since (1−t²)(2+|t|)² has maximum (9+6√3)/4. Elsewhere P ≤ 0. Expanding the expectation, the cubic cancels and the linear term vanishes by centering. Thus the energy check passes with probability at least

    [3j²−K−(1+j²)δ(2j−δ)]/[4.849 j²(j−δ)²].

At L4, fᵢⱼ ≤ ‖Lᵢ‖²_F ‖Lⱼ‖²_F = 128² Eᵢ Eⱼ, so √V ≤ 62E. The relaxed test with δ = .05 implies E < 28,000,000. The same secant costs less than .000265. The L5 and terminal encoding estimates are unchanged.

| Stage | K | δ | j | Full success above |
|---|---:|---:|---:|---:|
| L4 | 14.5 | .05 | 3.21 | .02522 |
| L5 | 4.75 | .16 | 1.92 | .02659 |
| Terminal | 8.9 | .16 | 2.68 | .02620 |

## Replay and limits of the evidence

Run `python3 -I late.py --replay first.csv second.csv`. The arithmetic checks use the binomial pool tail for each stock draw count. The per-frequency annulus estimate is 6.773·10⁻⁶ from [the filter bound](../../annulus.md). Divide by .65 and union over the 64 frequencies for the conditional outer mass. The resulting probability of a full pool of inner masks exceeds .9927. Only the constants and recorded summaries are checked by this command.

Each CSV records stage, simulation identifier, SHA-256 of the input bytes, then E, r, h, g, maximum t and the L5 Z bound (zero elsewhere), rounded **up** in units of 10⁻¹². Use `--runs DIR --export FILE` to compute the same statistics from a new [paired measurement](../paired/README.md). Transposition of a Gram block does not change f or t. Negacyclic correlations give its first row, after setting the zero-lag coefficient to zero for diagonal blocks. A second correlation gives HHᵀ, whose squared Frobenius norm is 128 times the sum of squares of that row. Integer coefficient bounds precede the signed base-2⁶⁴ multiplication.

The first 24 setup pairs passed the initial tests at all three stages. In a replication with fresh setups, one of the 48 L5 inputs had t = .05443481… on one block, above the initial .05 limit. The broader test, chosen after observing the miss, covered all 96 inputs per stage. The inputs within a pair are correlated. This is a check of scale, without any credit against the probability of reaching a history outside these conditions.
