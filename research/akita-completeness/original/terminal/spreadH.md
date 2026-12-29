# Exponential price for the centered response square at L4

This pays a quadratic part of H in [principal.md](principal.md) under the original first success rule. It handles the low, middle and high digits of a column together. Their independence would be incorrect.

Fix a comparison of the earlier law under which, given retained data and the prospective L2 masks, the 1,024 raw positions k have independent inputs. Use the unbounded high quotient off passing paths. Write ω, γ, t and β as in [fullray.md](fullray.md), and c=√t β. Put

    Uₖ₀=Σᵢ γᵢ lₖᵢ,    Uₖ₁=Σᵢ γᵢ mₖᵢ,    Uₖ₂=Σᵢ γᵢ hₖᵢ,
    Δⱼ=c Σ_{(3k+d) mod 512=j} (Uₖd−E Uₖd),     H₀=Σⱼ |Δⱼ|².

All three means are on the comparison at the stated conditioning, before any passage restrictions. In H the other terms in the amplitudes, including these conditional means, form a vector v. Thus H=H₀+2⟨v,Δ⟩+‖v‖². Neither cross terms nor v are dropped by this identity. This H₀ is unrelated to the initial matrix in [selfgrad.md](selfgrad.md).

## Scope and costs

Here is one application. Use any eleven donor rows permitted by [the grid comparison](../rank/donor.md), keeping its permissions and exceptions. Impose the mask tests of [jointquad.md](jointquad.md) including its earlier hypotheses as indicators. These tests and the existence of a grid retaining the other response inputs **are hypotheses**. At fixed retained cells use the comparison with a fresh L2 trial at cost ≤1.01 and the grid at cost ≤1.01. Let K be the maximum over odd frequencies of the sum of the squared evaluations of the eleven donor masks. No upper cutoff on K is necessary. The reached selected subprobability then satisfies

    log E 1_good exp(λ H₀) ≤ λ L.

| λ | 1 | 1.5 | 2 | 2.5 | 3 | 3.25 | 3.5 | 3.75 | 4 | 4.5 | 5 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| L | 3.06 | 3.08 | 3.11 | 3.15 | 3.21 | 3.24 | 3.29 | 3.35 | 3.43 | 3.73 | 4.50 |

For instance a quarter of a Hölder estimate pays for H₀ at log cost 3.43. The fixed-mask bound below also applies without any named input family, with arbitrary deterministic translations at every position. Only the stated local one-dimensional estimates and independent positions are needed. In particular one can hold positions fixed, paying zero centered fluctuation there and retaining their whole contribution in v. A marginal law integrating one row while omitting the remaining summands does not by itself give this comparison.

## Directional bounds

Project onto any unit direction in the complex plane, using the logical coefficient vector r. Write L,M,X,E for the centered projections of the low, middle, raw divided by 256 and rounding terms. The centered high projection is X+E with E=−(L+16M)/256. Uniform sufficient bounds are

* L has subgaussian proxy 2464, X has proxy 42.5·112 K/65536.
* |M|≤886, E M²≤2890, E M⁴≤57750000.
* The rounding term has magnitude ≤60 and second moment ≤13.

For the eleven donors the low estimate is [column4.md](column4.md) times ‖r‖²=112. The raw estimate uses the variance proxy 85/4 of a balanced digit, squared packing norm 2 and the definition of K. The uncentered projection on m+1/2 has mean bounded by 114(5.224 G^464+28 G^1364)<31 from [martcov.md](martcov.md). Its magnitude is at most 114·7.5. The directional second moment in [jointquad.md](jointquad.md) is ≤112(21.25+1.4)+353<2890. Its fourth moment there is ≤26250000. Centering the fourth costs at most a factor 11/5. Indeed

    (x−y)⁴ ≤ (11/5)x⁴ + 20 y³(y−x).

For y≠0 set z=x/y. Subtract (6/5)(z²+(5/3)z−79/20)² from the difference after division by y⁴. The remaining quadratic has positive leading coefficient and negative discriminant. Now use y equal to the mean. The rounding estimates follow by [high4.md](high4.md) using .52·114, and by the triangle inequality for standard deviations.

## A two-dimensional integral

At each j the six positions k are distinct and each role d occurs twice. A given k touches three different j. Applying Hölder successively in each independent k with exponent three on its three factors gives

    log E exp(λH₀) ≤ (1/3) Σⱼ log E exp(q |Δⱼ|²),      q=3λ.

This uses the joint law within a position only through its separate marginals after the split. For a fixed j, linearize by an independent standard Gaussian g in two dimensions. The projection argument is x=√(2q)c‖g‖. The two low terms contribute at most exp(2464 x²). For each high term split X,E by Cauchy. Together the two X terms contribute exp(2·42.5·112 K x²/65536). The remaining geometric mean of two rounding generating functions at 2x is bounded by their arithmetic mean.

The remaining integrand is therefore an average of generating functions of two independent M terms and one independent doubled rounding term, each in its own position, at the same angle. Use the subgaussian bounds first, before the angular average. Reversal of g cancels all odd powers in this remaining product. For either middle term use absolute moment bounds

    m=(1,0,2890,ceil(√(2890·57750000)),57750000,57750000·886,…),

with subsequent ratio 886, and for the doubled rounding term use e=(1,0,52,52·120,…). Let z be their binomial convolution m⋆m⋆e. Define

    D=1−4q c²(2464+2·42.5·112 K/65536),     h=4q c²/D.

After absorbing the subgaussian factors in the Gaussian density and integrating its radius, the resulting bound for each j is

    M(q,K) = D⁻¹ Σ_{i≥0} z₂ᵢ hⁱ i!/(2i)!.

The checker [spreadH.py](spreadH.py) verifies D>0 and sums through i=108. For the remainder use z₂ᵢ≤(2·886+2·60)²ⁱ and the decreasing term ratios h(2·886+2·60)²/(4i+2). This establishes the fixed-mask price 512 log M(q,K)/3. It uses no bound on v or on any realized digit evaluation.

## Returning to the original selection

The log of the series is convex in K. Each nonzero summand is a positive constant times D to a negative power and log convexity is preserved by summation. Bound 512 log M/q by its chord a+(b−a)K/K_max on [0,K_max], with K_max=11·31². The checker verifies upper endpoints a,b with lower exponential bounds. Thus the conditional price for H₀ is at most λa+uK where u=λ(b−a)/K_max.

Use the original prospective masks after dropping any remaining restrictions on them. For v=.0165 and k=830 the mask projection argument of [linear4.md](linear4.md) gives

    Pr[K>y] ≤ 64 exp(−vy)(1−33.6v)^−11,
    E exp(uK) ≤ exp(uk) [1+64u exp(−vk)/((v−u)(1−33.6v)^11)].

The second line follows by integrating the tail beyond k. This applies to the fixed set of eleven rows chosen before the prospective proposal. The grid and first-passage factors give the stated L. A different choice of comparison or number of donors must supply its own K average. No mask-test failure mass is included in this moment.
