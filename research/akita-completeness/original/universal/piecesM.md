# Thirty donor products on twenty separate projections with a fully exposed prefix

Use the prospective-mask comparison and notation of [hashM.md](hashM.md). This version reaches every column in [272,512), with separate comparisons on half-open intervals J of length eight starting at 272,280,…,344 and of length sixteen starting at 352,368,…,496. Keep **all other X₃ cells on J**. In each such marginal the one or two products supplying row 10 on J are independently uniform in the auxiliary law at variation below 2⁻¹⁶⁰. The union cost below 2⁻¹⁵⁵ for the twenty marginal comparisons does not assert joint freedom. These prices average over the independent L1 point. They are before first-passing density factors. As in hashM.md they allow all 640 positions revealed by T.

## Local tests and data

Keep the same exterior B₀ substitution. Use [piecesM.py](piecesM.py) for the indices t,a of the target T₁ product and auxiliary T₁ product respectively. In place of C,V of hashM.md use

    C={floor((512v+j)/3) : 0≤v<6, j∈J},
    V={floor((1024v+c)/48) : 0≤v<12, c∈C}.

For every X₂ response row represented in the T₂ products of X₃ rows 6 through 9 on J, add to V all its source columns, floor((1024v+c)/48) with 0≤c<1024. Write W=[0,256) outside V. Write U=W except at starts in [352,480), where U=W minus {2a,2a+1}. Use these rank tests.

* As in the first test of hashM.md require isolation of the native groups meeting U in X₁ row a at fixed P,D,Q₀, all other native words and the ten bands of setup.
* At X₁ row t use the native groups wholly inside W, restricted to native block indices ≥256 outside the six or fewer **high setup bands used in this comparison**. That is, remove block i if floor(i/64) is a band of any T₂ product on J. Require these groups jointly onto at fixed P, all other native words and the used high setup bands. D,Q₀ are imposed later. Use the whole listed collection, at least 53 groups.

For unit native readings on [0,640) and [1408,1792) in order, both tests hold exactly as in hashM.md. On [272,352) all T₂ products in one call lie on bands of one parity only, leaving other native positions available. For the longer intervals the t inputs used are already above 639. No unit layout is needed in the argument, only the two tests.

On J the last X₃ row is padding, so no D₂ data are used. Row 6 is past its opening portion. The six response rows use C, while all others are covered by the listed T₂ products. Keep all setup bands used. The tested T₂ sources other than the target have different X₂ rows from the donor. For X₂ row 29, C sees no consistency or upper B₁ or upper D₁ data. It uses the D₁ reduction only at starts in [352,480), through the H₁ branch. Keep the entire actual A₁ quotient and the B₁ reductions by the substitutions below. Neither the visible X₂ opening cells nor any entire opening row supplying the tested products uses opening a. Opening t can be needed and is preserved separately. These statements use Stock.foldParts and are checked in piecesM.py.

## The first hash including D₁ when required

Use the first collision proof of hashM.md at row a on U. Its outputs are T₁[a] and the actual A₁ quotient. Write z for the rank loss from 4095 of the key map on the difference of the two input arrays. Counting all nonzero duals as there gives

    E(qᶻ−1) ≤ 4 Σ_{r≥1} 2^(−325r) < 2⁻³²².

The 325 is after subtracting 64 bits per Hankel rank from the raw pivot cost, using the actual maximum number of top pivots. Also E q^(3z)<2. Indeed q^(3z) counts ordered triples of annihilators including zero. At maximum rank r≥1 there are at most 8 q^(6r) triples by the cumulative Hankel count of [tile.md](../rank/tile.md), with a common kernel divisor of degree r for one form at a time. Equivalently count the forms of rank ≤r by multiplying their kernel polynomials up to degree r. Test one with maximum rank. The pivot estimate still applies to it, giving an excess bounded by 16 times the sum of 2^(−197r).

At starts outside [352,480) only the first estimate is necessary. Otherwise include the 256-word D₁ reduction in the output. Only opening a changes through this map. Its two P slots at 2a,2a+1 have been excluded from U. If the two openings differ, at least one of their 256-word digit chunks has nonzero short difference, hence a unit. This gives an additional independent rank 256 on the key. For equal openings no additional rank is claimed.

To bound equality, use the interior opening proof of [terminal/raw.md](../terminal/raw.md) directly on the anchor. Keep columns outside U. At fixed output i and coefficient offset h, use all c in U for which the digit plane

    (8(256a+c−16768)+floor(i/16)) mod 11

is below eight. Crossing word groups are allowed here because the entire group is among the independent native words. Expose digits 8 and 9 and freeze all letters of the word if both vanish, otherwise expose the top and all unused letters. This preserves all exterior letters. When either exposed digit is nonzero the chosen low letters are conditionally independent and uniform. Different output coordinates use disjoint letters. At fixed i no two selected positions use the same underlying field word, since the plane advances by eight per column. Split the available contributions by column bit 7 or by bit 6 when bit 7 is Boolean. At most one Boolean axis is allowed, charging the complement.

The multiplicative moment recurrence of terminal/raw.md with the actual U and all eight possible row-coordinate phases gives exponent ≥368 without a Boolean axis and ≥267 with one. Thus outside total mass below 2⁻²¹⁸ the sum of the conditional divergences for the split coefficients is at most 1/512. At each passing exposure the conditional probability of any opening is at most 2q⁻⁵¹² by the same split convolution bound. The density of replacing the native words by full grids is less than two. Consequently on the true law, averaged over the unvaried exterior, the probability that two conditional copies agree in their opening with both passing is ≤4q⁻⁵¹². To see this without assuming grid uniformity at fixed exterior, for the first copy bound the largest passing atom conditional on the exterior. Its average is bounded by the probability of a prediction from exterior letters on the passing event. For this probability extend to the full grid, and then use the finer exposure estimate for the prediction. The opening depends only on this row's letters and the fixed point. Any exterior offset is a common translation in the equality test.

Use the good submeasure before the collision calculation. Its passing indicator is constructed from the independent anchor packets and point, so the pair calculation can still average the key P. If m is the conditional passing mass, the squared deviation used here is the output size times the sum of squared passing probabilities minus m². On averaging, the extra cost for the equal-opening case is bounded by

    q²⁵⁶ E[qᶻ 1_{same opening, both passing}]
        ≤ q²⁵⁶ · 2^(1/3) · (4q⁻⁵¹²)^(2/3).

The remaining cost is bounded by E(qᶻ−1). Cauchy with its factor 1/2 gives variation below 2⁻¹⁶¹, besides the discarded mass. One can now discard the passing indicator and use independent replacement outputs in the comparison. Keeping the actual D₁ reduction is not required after this substitution.

## Releasing the donor source and the donor images

Apply the second collision argument of hashM.md to the designated native groups at t. Hold D,Q₀, imposing at most 2558 scalar equations beyond the second input test. Also keep opening t by conditioning on its contribution from these groups, at most q⁵¹² possible values. This last function of the group input and point is independent of P in its coefficients. Conditional on the preceding linear observations the input x is uniform on a translate of a fixed kernel K. When the opening contribution is also held, a second conditional copy is uniform in

    {x′∈x+K : contribution(x′)=contribution(x)}.

Thus the pair law averaged over the observations is independent of P. Its diagonal probability is at most q⁵¹²/|K| by summing the squared conditional atoms over the cells of the partition of each coset. With |K|≥q^(53·256−2558) the hash to T₁[t] costs less than 2⁻¹⁵⁰⁰⁰. Recompute the necessary later readings, keeping the previously substituted outputs.

At most six ordinary cells of the newly uniform product occur in C. Keep their raw digits, costing at most 6·512 bits by the same partition argument. Given these values, take conditional copies of the uniform product. Their pair law remains independent of the original key, now taken on all used setup bands. For the one or two Y products and the relevant B₁ reduction the key windows of eight big positions are disjoint as checked in piecesM.py. Their total output dimension is at most 512. Any unequal inputs have a unit difference somewhere in each window. The averaged collision argument gives variation at most

    (2^(6·512) q^(512−2048))^(1/2)/2 < 2⁻¹⁵⁰⁰⁰.

This yields independent donor products in the required marginal. All retained readings on J are then computed as stated. Each comparison uses the earlier marginal before selections and can pay the same selection factors as hashM.md. The twenty projections do not justify joint replacement on their union.
