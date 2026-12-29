# An L3 image from dependent halves without a free product

Fix any input and ordinary point and the returned root proposal. Use an X₂ row 16 through 28 and one of its ten bands as in [everyraw.md](everyraw.md). Read the touched native products T and the band's setup B before the nine T₁ products Y. The first and last products provide their second and first halves respectively, the middle seven their whole words.

At fixed T,B take one of the two big signs on each endpoint product and hold the **other** sign fixed. Let C denote the scalar direction space of the visible Y words, the projection of the remaining setup kernel. It is fixed by T. For J a subset of the nine products let C[J] be its directions supported on J, let n(J) count visible halves there and put h(J)=dim(C[J])/1024. Then h(J) is integral. Use the test

    2 h(J) > n(J) for some J and some endpoint choices.

For example it suffices that the sum of the two big sign ranks of the nine Y products at fixed T,B is at least **11**. The two extra observations cost at most two big sign dimensions and every remaining variation is visible. An alternative is rank at least eight for the seven middle products through both whole endpoints.

On histories passing this test the T₂ image on the band has a uniform comparison **retaining T,B** except for variation below **2⁻³²⁷**. This applies to the joint reached law by discarding later stopping indicators as in [grouped.md](grouped.md). It needs no lift, no marked half of [coloop.md](coloop.md) and no claim of independence across bands. It does not price failure of the test. Run [halfspace.py](halfspace.py).

For instance the following pattern of affine directions suffices even though no individual half is free through the others. On three middle products impose one sum-zero equation on each sign and allow all such changes, holding the rest fixed. This gives h=4 and n=6. The comparison allows all on-leaf coefficients and does not require this particular pattern.

## The weights

At fixed T the Y map is ring-linear. A pure big sign of a product is visible on either half via an invertible map, since the second half is ±ι times the first. Consequently C and each C[J] are images of direct sums of sign spaces by injections, proving integrality. Moreover simultaneous multiplication by X acts as a signed cyclic shift in each full product and as a shift with nonzero last-coordinate multiplier in each visible endpoint. The two sign fields need not be identified. This monomial action is transitive on the scalar positions of each product.

Choose endpoint signs and J maximizing s=2h(J)−n(J) by T alone. Freeze the Y outside J as well. Write n=n(J) and W=C[J]⊥ in the 1024n positions of J. Denote projection rank on scalar coordinates A by r(A). For every union A of products inside J,

    |A|−2r(A) ≤ 1024s,

since |A|−r(A) counts dimensions of the original directions supported there. Equality holds on all positions.

On bases of W, meaning coordinate sets projecting W bijectively, take a probability mixture whose vector x of inclusion probabilities has least squared norm. Existence and uniqueness of x follow by compactness and strict convexity. The monomial action also preserves the dual by inverse transpose. Thus x is constant within each product. Every basis with positive probability minimizes its weight sum for weights x, by taking a directional derivative toward each basis and averaging. Hence each initial segment A of complete levels of increasing x has Σᵢ∈A xᵢ=r(A). Indeed any minimum basis lacking this many independent coordinates in A would permit exchanging an outside coordinate for one in A of strictly smaller weight. Applying the displayed inequality just before the highest level gives max x≤1/2. For a level of k halves, its rank increment is 1024a for an integer a by the dimension formula, so the common weight is a/k.

Set θᵢ=min(1,2−4xᵢ). In half units their total e=Σθᵢ/1024 is integral, the sum of min(k,2k−4a) over levels. Thus e≥s and e≥s+1 when s>0 without any zero-weight level. A zero-weight level gives a whole free half because W vanishes there.

## Fourier bound

Fix one nontrivial character on the target. With B fixed it induces at each word i of J a unit phase function of the word's eight digits. Let Fᵢ be its normalized scalar Fourier transform and Aᵢ=Σ|Fᵢ|⁴. Then Σ|Fᵢ|²=1. By Fourier inversion on the affine coset, the absolute conditional character mean is bounded by

    Σ_{v∈W} ∏ᵢ |Fᵢ(vᵢ)| ≤ ∏ᵢ ‖Fᵢ‖_{1/xᵢ} ≤ ∏ᵢ Aᵢ^(θᵢ/4).

For the first inequality take out suprema at xᵢ=0. Apply Hölder with the basis mixture, each basis using |Fᵢ|^(1/xᵢ) on just its coordinates, whose sum over W factors exactly. For the second inequality interpolate counting norms between powers two and four, using power four alone for higher powers.

When e≥2 this is at most the largest product of Aᵢ^(1/4) on any two visible halves, since θ is constant within a half and 0≤Aᵢ≤1. The choices may be adaptive. Square, sum the bounds over at most 2¹⁶ choices and drop all rank indicators before averaging B. For a fixed choice the argument of [onefresh.md](onefresh.md) bounds

    E_B ∏ Aᵢ^(1/2) ≤ 2^(−4.657·2048/2).

Indeed a nonzero character on the small ring gives independent uniform digit coefficients, or independent first-half coefficients paired by a fixed multiplier ±ι with their second halves, after transposing the packing. Split into the two halves in each 128-word group and apply Cauchy. Within each part the word coefficients are independent. Expanding the fourth sum at one word forces two ordered digit sums to agree and costs at most q(2³²/q)⁴ c⁸ < 2⁻⁴·⁶⁵⁷, where c=Σ_{|j|<16}(16−|j|)²/16⁴. Here the grid extension bounds only the positive counting probability. The field law in Fourier inversion is exact.

Parseval on the 128 output coefficients followed by Cauchy gives mean variation below 2⁻³²⁸. This retains all conditioning data on the comparison branch. The restriction to that branch is by T only. The estimate averages over the original B marginal, without any independence assumption after reading T.

For e=1 there is a free half. Hold the rest and apply the collision argument of [everyraw.md](everyraw.md). Two distinct arrays change a packed cell by a unit. Dropping branch indicators, mean variation for the hash of the uniform half over B is at most q^((128−1024)/2), per half choice. The arbitrary translation from the other readings drops out. This costs less than 2⁻¹⁹⁰⁰ over all choices. Together the two branches give the asserted price. As usual trim excess on each retained marginal to turn variation into a common nonnegative upper comparison.

## Several bands and smaller freezes

For b fixed distinct bands replace B by their union. The proof uses any one active band in a character, holding the others fixed on the unrestricted setup law for the fourth sums. With e≥m choose m visible halves instead of two. Variation is at most

    2^(2048b + 8 − 4.657·1024m/4).

For b from 1 to 9 the respective m values 2,4,6,8,9,11,13,14,16 each give below 2⁻²⁰⁰. Separately a zero-weight level suffices for up to seven bands by the collision argument, below 2⁻¹⁹⁰⁰.

For the Fourier estimate alone one may preselect a subset L of products and freeze only the B slots multiplying those products. Hold the remaining Y readings instead, computing C on L and optimizing J within L. Every visible half uses four entire big slots per band. Given all Y, the remaining terms from outside L have zero character average or a linear phase in the varied words times a constant, by the uniform affine setup law. Linear modulations merely shift scalar Fourier coefficients. Hence the same bound holds, retaining the reduced observations, whenever the stated m test passes. This version does not use the collision argument. A union over preselected alternatives costs their number.
