# A₁ in the two-block, a=0 branch

Use Stock.Challenge with the hypotheses of pairgap.md. Fix the native input, query and root proposal before setup. Draw a fresh L1 proposal independently. Write D=2048, q=2³²−99. Run python3 -B qone.py.

Except on joint mass below **0.000013**, on affine leaves preserving X₁ and the L1 proposal, each aligned 128-word block of Stock.aQuotient at level one is uniform over the prime field on the following coordinates. Keep [0,2047), omitting at most four further sites in [1791,2047). These extra omissions are chosen before reading A₁. There are none except possibly for G={1013,1014}. Site 2047 is identically zero. These are separate block marginals. No other L1 setup readout is held. L1 admission is fixed on the leaves, and is dropped in pricing bad mass.

In X₂ this concerns the row-29 cells 224+16j+b for 0≤j<8 and 0≤b<16. Indeed after 192 cells come 32 consistency cells and then eight planes of sixteen A₁ cells. The omissions are in the source words before Stock.pack, repeated over the eight planes. They can touch block 13 only at its last source word and otherwise only blocks 14,15. The result does not assert uniformity of radix digits or of packed cells.

## Directions and the central tests

The two native rows are proportional over R=Fq[X]/(X^D+1) by the zero root response and the unit masks in pairgap.md. One native reading T therefore suffices to fix T₀. Each active native entry is a unit by universal/marginal.md, so T is uniform on R. Use T from the larger g. Its eleven consecutive raw slots in X₁[109] begin at 16768+11g−109·256. Call them I. Choose eight spare slots S in [2,32) avoiding both packets. Only row 109 is active and its multipliers vanish on S.

Fix all setup outside I and S, then T, then the full 255-word first formal root compression product on B₀ bits. These are successive linear observations: given T, B₀ uses only setup from slot 1287 onwards, D₀ vanishes, A₀ uses only T₀, and the second compression uses slots 0,1. The first compression C uses only the final two width-128 cells in each slot 0 through 31 since only the final B₀ slice can contribute. Thus X₁ is fixed and setup is uniform on the leaf. On this leaf A₁ is affine. For I entirely above 31 the spare slots can simply be held fixed as well.

Write M for the stride-16 expanded mask of row 109 and a,b for its least and greatest exponents. Exclude a≥768 or b<1024 at cost ≤(binom(80,31)+binom(64,31))/2⁹⁸ by Stock.laterMask. For a nonzero test λ in one aligned block let u,v be its least and greatest indices. Let Wᵢ[l] be the pullback coefficient on setup slot i, exponent l. For a monomial Xᵏ of the raw multiplier at i it is

    Σₚ M[p] λ[k+p+l−D] (1{k+p≥D>k+l} − 1{k+l≥D>k+p}).

Extend λ by zero. This follows by expanding Stock.aQuotient. If neither intermediate product wraps the two terms agree, and if both wrap they also agree. A single wrap forces the total exponent into [D,2D).

Suppose v≥a and u<b. Vary just the first 1792 setup words of each slot in I, imposing T. In the map from a raw multiplier to W restricted to these words there are two rank bounds.

* For k from D−b to D+u−b inclusive the leftmost pivot is l=D−k+u−b with coefficient M[b]λ[u]. This gives min(u+1,1792) pivots after truncation.
* For k from v−a+1 to D−a−1 inclusive the rightmost pivot is l=D−k+v−a with coefficient −M[a]λ[v]. This gives max(0,1791−v) pivots.

In either list the pivot exponents are distinct. The better rank is at least 832. If λ vanishes on the allowed directions, the concatenated W belongs to the row space of T on the restricted slots, of dimension ≤2048. Consequently this imposes at least 11·832−2048≥7104 scalar equations on the raw digits. The raw digits determine T and each has at most eight choices. Their original probability is therefore bounded by 8^(11D−7104)/q^D per test, before any conditioning. Sum over at most 16q¹²⁸ tests.

## Endpoint tests

Put Zᵢ=MXᵢ in R, where Xᵢ is the raw slot. If v<a then Wᵢ is supported at l≤v and Wᵢ[v]=−λ[v]Zᵢ[0]. If u≥b then Wᵢ is supported at l≥u+1 and Wᵢ[u+1]=−λ[u]Zᵢ[D−1]. These follow from the single-wrap formula. In the latter case omit u=D−1.

For either endpoint vector z of eleven Z values a prescribed linear subspace of dimension d costs at most

    L(d) = 8^(70+d) 5^7 / q^8.

Indeed choose one tap. Its eleven selected digits occupy the same offset modulo 256, one in each raw slot. In the eight field words of T at that offset the selected plane indices are 8i+h modulo eleven for i=0,…,10 and a fixed h. They hit every plane once. Freeze the other digits, leaving at most 8⁷⁰5⁷ choices for them since the top digit has at most five values. The selected digits enter the eleven outputs separately with invertible coefficients. A d-coordinate information set gives at most 8ᵈ choices. Divide by the original q⁸ and integrate over all other words. We will also use this bound for spaces depending on independent replacement B₀ bits below.

For low tests vary the raw slots on [v,1792), retaining T. For high tests with l=u+1<1792 use [0,l+1). For packets entirely above 31 the latter works for every l<D. The attainable vectors at the tested boundary have codimension ≤1, with one common containing line for their annihilators in each orientation. Indeed after translating the interval and if necessary reversing the shift, T reads successive powers of X or X⁻¹ on eleven fixed columns. With length n, the last-coordinate projection of its kernel grows with n by shifting. Its codimension is the rank increment at n, so these increments decrease and sum to at most D. All lengths here exceed D/2. The annihilators are nested, hence the two orientations cost at most 2L(1) altogether.

## High endpoint with a packet below 32

Only l in [1792,2048) remains. For max G=1015 the packet starts at 29. On its eight slots 32–39 use the entire prefixes [0,l+1) with T fixed. The same common line argument costs at most (2³²/q)⁸(5/4)⁸(8/5)8⁻⁷ < 0.00000455. Indeed among the eight selected digits at most one is top. Counting all digits costs (2³²/q)⁸(5/4)⁸, then replacing the eight digits by one free coordinate saves at least 8⁷·5/8. No extra omission is needed.

For G={1013,1014} proceed as follows. To price the following rank tests and z events use universal/initial.md on the sole active B₀ slice. Outside mass below 2⁻¹¹³⁶, its reduction is uniform through T. Drop the good indicator after replacing this reading by an independent vector of 256 field words, then use the independent full bit grid at density (2³²/q)²⁵⁶. The tests use only T, M and those bits. This is a prior estimate, before holding the affine leaf observations.

If no spare slot has a native coefficient, the C image on S has codimension ≤1 except at cost

    2⁻¹²⁸ + binom(127,2) 2⁻³⁰.

In fact the sixteen independent binary degree-127 homogeneous multipliers must have a common divisor of degree two for larger deficiency. Charge a zero first multiplier separately. Select two labelled projective roots with multiplicities of the first. The other fifteen must each satisfy two independent linear equations, costing two bits each. The image dimension fact is proved below. Modulo this image impose C on the T-preserving raw prefixes [0,l+1). This adds at most one to the sum of the leading-coordinate codimensions beyond their native increments, by telescoping the additional ranks on nested prefixes. Omit that site l−1 if it occurs in the tested range. The other leading vectors are exactly the native projections and cost ≤L(1).

Otherwise use one native spare pivot to restore T. On the remaining seven spare slots take the fourteen final cells. Conditional on the pivot bits their individual C contributions after correction are

    x ↦ hᵢ x + Aᵢ x,

with independent binary degree-127 forms hᵢ up to sign and fixed linear translations Aᵢ, since T correction is fixed. The image has codimension at most 24 except at cost below 0.0000035 as proved below.

Now on raw slots vary [1792,l+1), correcting T on the pivot and imposing C modulo that spare image. The attainable leading vectors have codimensions dₗ equal to successive rank increments of this residual map on nested prefixes. Thus Σdₗ≤24. Omit the four largest positive dₗ at sites l−1, breaking ties by index, or all if fewer. The remaining maximum d is at most four, and the remaining sum is at most 24−4d. Since failure at l forces z into the annihilator of the attainable leading vectors, the total cost is at most

    256L(0) + max_{1≤d≤4} (24−4d)(L(d)−L(0))/d,

by convexity. All projected spaces and omitted locations here depend on the bits and fixed native coefficients alone. Take the worse of the two spare cases, including rank costs, before paying bit density.

## Translated products

For homogeneous forms of degree 127, multiplication by arbitrary degree-127 forms has combined image of codimension the degree of the common divisor, unless all forms are zero. After dividing by the common divisor choose two coprime linear combinations over the algebraic closure, avoiding the finitely many roots of one nonzero combination. Their images overlap exactly in multiples of their product. Counting dimensions gives the claim, including constant quotients. Extending scalars preserves rank.

Process independent groups of 3,3,4,4 cells. If the prior deficiency is c, bound the conditional probability of deficiency ≥j after n new cells by taking two independent copies of this group with identical translations. If both events hold, the difference products modulo the prior image have combined rank at most 2(c−j). Their unprojected image has deficiency at least k=2j−c. Take the square root of the following upper bound for this event. Use one for k≤0 and 2⁻¹²⁸ before the square root for k≥128, since then the first difference vanishes.

For 1≤k≤127 charge the zero first difference at 2⁻¹²⁸. Otherwise choose a degree-k common divisor. Let u be its total multiplicity at zero and infinity, v=k−u. For each of u+1 splits the required edge coefficients vanish in all n differences with probability 2^(−nu). Choose the remaining v roots with multiplicities among the first difference's remaining 127−u labelled roots. For each other difference the conditional probability of divisibility by this remaining factor is at most

    (binom(2m,m)/4^m)^v,    m=floor((128−u)/v),

interpreted as one for v=0. Multiply for n−1 differences and sum over choices. The selected factor can have coefficients over an extension field.

For a finite nonzero factor of degree v, take remainders on m disjoint runs of v consecutive coefficients. Each run maps isomorphically over the algebraic closure onto the remainder space since X is a unit there. Regard the finitely many columns as vectors over the base field in a finite extension. There is a single base-field linear projection to v coordinates invertible on each run: a random linear map fails on a given v-dimensional span with probability ≤1/(q−1), and m<q−1. Divisibility implies zero after projection. By finite Fourier inversion each difference coefficient contributes cos²(πt/q) at frequency t. Drop unused factors bounded by one and apply Hölder with exponent m across runs. The frequency change on each run is invertible, giving the v-th power of the mean of cos^(2m)(πt/q). The mean is binom(2m,m)/4^m by expansion since m<q.

The checker rounds tails upwards on a 64-bit dyadic grid and takes running minima. For each c these bounds on the tails of the new deficiency give a dominating law by successive subtraction, truncated at c. The law is increasing in c since 2j−c decreases. Starting from 255 and iterating therefore gives an upper bound for the final tail without assuming independence of the ranks.
