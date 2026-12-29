# One pre-mask integral after removing 64 images

This uses the original fresh law at every input, with no source counts or rank assumptions. Unlike the 126-image [discounted test](prescore.md), the following sufficient condition is one integral of a sum, without a residual maximum. It removes every realized L2 response reading. It does **not** establish the remaining estimate for the actual distribution of X₂, setup products and opening.

Fix the input and ordinary query. Use the fresh prefix through two passes and draw the independent L2 endpoint before the L2 masks, as in [EndpointLaw](../EndpointLaw.lean). Write ∫₂ for this submeasure including setup and all earlier proposals. Do not divide by any passage probability. As usual use Vⱼ with the binary allowance, nⱼ=9+1{j<80}, r=1.00435 and the predetermined structural flag σⱼ of [rotationgain](rotationgain.md).

## Premask observations

At physical column j let t=(⌊j/8⌋+2) mod 64. Remove just the designated product 160+t. Thus Iⱼ is its one plane and

    Yⱼ = Lⱼ+Mⱼ+Hⱼ−9632−2·5170,
    Rⱼ = Vⱼ−Lⱼ−Mⱼ−Hⱼ−Iⱼ−(nⱼ−5)5170,

using the low, middle and high pairs at their own [physical addresses](../columns.md). R uses 236 other products, opening and binary allowance. No L2 draw is needed to compute R. For a multiset N define

    U(N) = r^(∑_{j∈N} Rⱼ) E_ξ[1{L2 pass} r^(∑_{j∈N} Yⱼ)].

The expectation is over prospective L2 masks with X₂ fixed. The price in prescore gives the second factor. It can be replaced by an upper bound.

Group columns by t mod 7. For each class g use u₉=.816, u₁₀=1.8336, w_g=∑_{j∈g}uₙⱼ/499.2 and qⱼ=uₙⱼ/(499.2 w_g). Let δ=max qⱼ within g. Use F_g as defined below. Take A a subset of k=0,…,4 distinct members of g. For k>0 use N=A and separately N=A+i for each i∈A. In the latter case i has multiplicity two. For k=0 use just the empty set with U=1. Define the positive coefficient

    λ(g,A,N) = w_g/(.78 F_g) binom(4,k) k! (.36²⁷)^(4−k)
               · ∏_{j∈A}(qⱼ Cₙⱼ′) · r^[−1024k−17931·1{N≠A}],

with Cₙ′ from [coupled](coupled.md). The 17931 is a lower bound on c(n,σ)+3000−9632−(n−2−σ)5170 over the four types of [highcharge](highcharge.md).

## The integral and the remaining target

Let b(a) be the rounded upper bound on max(1,(ρ¹²⁸ E r^(aW))^(1/a) r^(−5170)) from coupled.plane(a) divided by coupled.SCALE. Here W is a packed independent plane, ρ=2³²/(2³²−99). Choose one allowance h from the table below. For each distinct j∈A of multiplicity m in N, set z₁=708, z₂=2212 and form

    K(N) = ∏ b(3m)^m,
    Z(N) = ∏ [r^(h+zₘ) b(3m/2)^(nⱼ−5)]^m.

Define weights ω=λ K Z over all the indicated triples (g,A,N), including empty subsets. Let W₀=∑ω. The remaining sufficient condition is

    ∫₂ ∑_{g,A,N} (ω/W₀) [U(N)/Z(N)]^(3/2) ≤ comparison.

| h | Upper bound on 2¹³⁶ W₀ | comparison |
|---:|---:|---:|
| 1024 | .046872 | 96 |
| 850 | .002865 | 6400 |
| 710 | .000352 | 149000 |
| 600 | .000078 | 1430000 |

These are alternative normalizations. For scale only, use independent balanced low and middle digits in the mask expectation and independent planes in the residual, with high and binary energies totaling at most h in each column. The four low and middle planes after centering have price per occurrence at most zₘ by the two plane checks in prescore. The 3/2 norm of the remaining nⱼ−5 centered planes is then bounded by the corresponding b factors. Thus the comparison would cost at most one in that model. On the real law neither these independence assumptions nor the high allowance is asserted.

## Proof

Use the weighted tangent bound (2) of highcharge with the new classes. For k=1,…,4 draws left use w=1−(4−k)δ and the small-entry factor

    w (1−.15δ/(w−δ))^[27(k−1)].

At k=2,3 take the minimum with

    k q [y max(.36,1−q(y−1)/(w−q))^(k−1)]²⁷

over q in this class and y=1.15, 1+.64(w−q)/q. F_g is the product of the four resulting factors. This is the induction in highcharge with Jensen alone at k=1 and all k placements of one exceptional entry when k=2 or 3. At k=4 use the tangent proof and all four placements for a large entry. The fourth factor is exactly the small-entry factor, bounded above by (1−.15q/(1−q))⁸¹ for every q in g. The checker tests all new weights at every required ordinary and structural price bin. Thus the sum in (3) of highcharge dominates one on bad admission outside the rotation exception.

Set β(N)=r^[∑_{j∈N}(Iⱼ−(1−σⱼ)5170)]. Expand the four-column sum by its active subset as in prescore. The unchanged inactive weights sum to at most one per draw. The binomial and factorial factors count placements and orders of A. The base term contributes Vⱼ−9632−(nⱼ−2−σⱼ)5170−1024 for each j in A. The extra term for i contributes Vᵢ−c(nᵢ,σᵢ)−3000, bounded by Yᵢ+Rᵢ+Iᵢ−(1−σᵢ)5170−17931. Drop activity indicators and average prospectively with L2 passage. This gives the upper bound ∫₂ ∑ λ β(N) U(N) on the retained bad mass.

Use the common [heldbands](heldbands.md) submeasure. All designated products of a class occur on different bands since their indices advance by multiples of seven within 64 consecutive positions. They use just rows 16 through 22. Drop earlier passage to price their nonnegative test. Each structural zero contributes one to β. For each other product extend its whole field law to the grid at cost ρ¹²⁸. Distinct columns use distinct independent planes on this grid even in a common tile. Thus ∫₂ (β(N)/K(N))³ ≤ 1 on that submeasure separately for each N.

Apply Hölder jointly on this measure and the index law ω/W₀. The retained mass is at most W₀ times the displayed integral to power 2/3, since the second nonnegative test may drop the heldbands restriction. No factorization of the actual setup law was used. Add .00049 · 2⁻¹³⁶ and 2⁻¹⁴⁹⁰ for rotation and heldbands respectively. Each row therefore suffices for the .992 transfer of [Stock.fresh_exceptional](../DrawLaw.lean).

Run [premean.py](premean.py) after prescore and highcharge. For k and a specified number of type-ten columns the checker counts sets by two binomial coefficients. It multiplies each base term by one plus the sum of the ratios for repeating its individual members. All estimates use rational arithmetic, including the final cubed comparison. Printed decimals are diagnostic.
