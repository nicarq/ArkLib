# Releasing raw words while retaining the full L1 suffix

**Which hypothesis does this eliminate?** For every request, ordinary query and returned root proposal assume only that T is onto on big slots [640,2560). No local extension of [dshift](dshift.md) is needed for this partial version of the [45-product law](complete.md). Keep the entire suffix, including all 48 translations omitted in [cut12](cut12.md). Instead omit at most 55 groups of 256 words' worth of raw T₁ entries as specified below. The remaining individual field words of **all 45** products are compared jointly. This law does not supply independent omitted words or a joint comparison of different omission patterns. Run [guards.py](guards.py) and [guardhash.py](guardhash.py) after the checks of plainhigh, pin4 and suffix.

Work on the original unnormalized law of reaching X₂, with the [actual sampler](../Challenge.lean). Fix a rule for the omissions depending only on a prospective L1 mask tuple and parameters independent of setup and the L1 point. Outside mass below 2⁻¹⁸⁶, on nonnegative tests of the retained data the joint law is bounded by its **original retained-data marginal** followed by independent uniform words on the released positions. The retained data are the L1 masks and point, the observations Ω below, the upper A₁, both late formal B₁ products and hence all X₂ except the raw T₁ strip. They include no further function of the omitted raw words. This assertion is before L2 selection. Independent prospective draws can be adjoined. Extending the released words to the full radix-16 grid costs at most (2³²/q)^(45·2048)<1.01 by positivity. A finite list of rules can be made simultaneous as separate dominations by summing their discarded masses.

## Choosing the omitted words

Let Yₜ=T₁[t] for t=65,…,109 and n=2048. Write mₜ for the expanded L1 mask. Group the n words in each row into eight chunks c of 256. Its source in the raw X₂ strip starts at physical cell 15808+16(8t+c). By [Stock.outerProduct](../StockFold.lean) the setup slot multiplying this chunk's eight radix-16 planes in its late B₁ slice is

    i=8(t−55)+c  for t<82,       i=8(t−82)+c  otherwise.

Choose omissions H as follows, always before reading setup.

* Take two disjoint [guards](guards.md) of at most seven rows in 66,…,108. In each of their rows omit any one chunk c=1,…,6. These are G₁,G₂.
* Among **all 45** rows choose one with the smallest occupied mask index and one with the largest. Omit the first 128 words in the former and the last 128 words in the latter. These are D. The same row can serve both roles.
* Choose 20 further distinct setup slots at matched positions (t,c),(t+27,c) with 66≤t<82, 1≤c≤6. Omit both chunks in each matched pair. These are J. No such slot may be a guard slot.

Let S be the set of setup slots of all the omissions. Require 6≤|S∩[0,128)|≤17. Then |S|≤36 and at most 30 slots are in the upper half. Distinct guard chunks can use a common setup slot. These rules make J slots disjoint from all the others.

There is ample choice even when avoiding the 48 translations of cut12. In tile units of 16 cells, avoid tiles 14 through 21 and 24,25 modulo 64. In every guard row at least one interior chunk is available. Of the matched slots 17 in the lower half and 47 in the upper half avoid all these tiles at both occurrences. If the first two steps used l low slots, take max(0,6−l) further low slots and the remainder high. Both choices fit even after the preceding exclusions. Only the two half-chunks D can then hit the old 48 positions, at most one position each. In fact their tiles start at 28+8t or 35+8t modulo 64 respectively and their affected within-tile residues are the even or odd ones respectively.

## Actual observations and Fourier expansion

Use T,D₀,A₀,B₀ and the first formal root Y compression in the original order, holding the first 16 setup slots. As in [pin4](pin4.md) these determine X₁. Keep F=Y₀,…,Y₆₄, formal D₁ and the two early formal B₁ products, and the slots S. These observations form Ω. The early slices use only F. Both L1 compression layers are determined by this record and the two late B₁ readings. All observations are affine at their turn. The first 16 slots and S are held as **values** here.

Write R for all released raw words and H for the omitted ones. At fixed Ω and a candidate r for R let B′ be the two late formal B₁ readings using r and zero on H. These are linear maps in setup. The complementary contribution L(H) uses only setup in S. For a half-chunk the corresponding individual digits are zeroed, leaving its other half in B′. The 2047-word upper A=A₁ is affine on Ω by [Stock.aQuotient](../StockFold.lean). On that leaf consider the map

    (R,H,A,B′)

and its direction-image annihilator N, which may depend on r. An element is written (g,ν,β), with g=(gₜ) on the 45 raw products. For each H the matching target at observed (r,a,b) is (r,H,a,b−L(H)). This is exact even though B′ was constructed at a candidate.

For a length 4095 formal product P define

    hₜ(P)=θₜ(red P)−ν(upper P),
    θₜ(red(mₜ y))=gₜ(y)+ν(upper(mₜ y)).

The mₜ are units by [suffix](suffix.md), so θₜ exists uniquely. In particular hₜ(mₜ y)=gₜ(y). The transpose of the row-t contribution of g,ν on a setup increment u at slot i is hₜ evaluated on the formal product of u with red(mₜ X₁[t,i]). This follows by expanding the two terms of the quotient, since their reduced products agree. The response is the field linear formula on passage. For rank probability bounds extend by that formula before discarding passage.

Call the candidate good if every element of N has all hₜ equal to a common h of Hankel rank ≤84. This test uses Ω,r and no H. Its cost on the true candidate is proved below.

Let A₀′ be the actual affine image of A on Ω and W its direction space. The pure ν characters in N are precisely W perpendicular, independent of r. Average the uniform affine-image formula for (r,H,a,b−L(H)) over H, or equivalently sum its probabilities over H. For a in A₀′ the result is the reference mass

    q^(−dim R−1022) / |A₀′|

times a sum over N modulo these pure characters. Outside A₀′ the actual probability is zero. Each term is a constant phase of modulus one times

    E_H e_q(g_H(H)−β L(H)),

where H is now a free uniform field vector and e_q is the standard additive character. The constant phases are multiplicative in the dual element because they come from the target minus an affine representative. They are unchanged by pure ν at this a.

## Why no count of h is needed

By [the homogeneous kernel description](../rank/tile.md), a rank ≤84 sequence h decomposes into a sequence f satisfying a recurrence of order ≤84 with both end coefficients nonzero and two sequences supported at the first and last 84 entries. Indeed remove the powers of the two coordinate variables from its minimal homogeneous recurrence. On deleting the corresponding initial and final entries the remaining recurrence holds at every shift. Extend that middle sequence uniquely in both directions. Recurrence of order zero gives the zero sequence. The same zero-run argument gives uniqueness of f, since a difference of two such sequences has recurrence of order ≤168 with both end coefficients nonzero. Thus the finite recurrence part is additive on the low-rank space in N. For a sum, the three recurrences together have order at most 252, still below the common middle length.

On an interior chunk c=1,…,6 the gₜ coefficients therefore depend only on f. On either guard the map from the list of f to those coefficients is injective. Indeed their difference evaluates the consecutive shifts of mₜ against a sequence with an invertible recurrence of order ≤168. Vanishing on 256 successive indices forces vanishing on the whole bi-infinite continuation for that row. The mask polynomials of the guard have gcd a monomial, invertible under the bilateral shift. A polynomial Bézout combination therefore annihilates the difference by an invertible shift, proving equality.

For h supported only at the ends, every gₜ is supported on the first and last 84 words of Yₜ. The two chosen half-chunks D detect the whole g. For the leading part, if any mask has a nonzero pairing, the support endpoint of h is at least the lowest exponent attained among the mₜ. Pair the attaining mask with the shift moving its lowest term to that last nonzero initial entry. The shift is in [0,84) and no other term contributes. Reversing the two polynomials of degree bound n−1 and the length 2n−1 functional gives the same argument at the high end. Hence elements with β=0 and g_H=0 are pure ν on good candidates. The β=0 sum is exactly one.

For fixed β and f the remaining elements form a coset of the subgroup with β=0 and zero finite part, modulo pure ν. All their differences in the H phase act only on D, and the map to characters on D is injective by the preceding paragraph. Sum this coset **before taking absolute values**. The character sum over the subgroup is its order times an affine equality indicator on D, of uniform expectation one by injectivity. All remaining phases there have modulus one. Hence the cost of that part is at most one. This uses no duplication of an extreme witness.

On guard i write Pᵢ(f) for the normalized average of its phase over its own omitted words. Define Pⱼ(f) similarly at each of the twenty matched slots, using both chunks there. At fixed S the H phases factor over these disjoint sets of words, since L sums the per-word digit contributions. Even common setup slots between guards cause no problem. Thus the absolute comparison error divided by the reference mass is at most

    Σ_{β≠0} Σ_f |P₁(f) P₂(f)| ∏_{j matched} |Pⱼ(f)|,

where the guard subscripts are separate from the matched indices. Enlarge f to all bi-infinite sequences of the specified order, a finite list independent of setup. For fixed β and fixed guard slots, Parseval on either guard gives Σ_f |Pᵢ(f)|²≤1 by injectivity, since the function transformed has modulus one. The same list and these inequalities apply regardless of r, the other observations and rank success.

Sum the reference mass over (r,a,b) and discard the good indicator on this nonnegative error. Average on the original setup, with passage indicators dropped. The matched slots are independent uniform and independent of the guards. For each fixed β,f, let s≥1 be the larger of the two width-256 Hankel ranks of β. At one matched slot, squaring its average and integrating the slot kills every pair of assignments whose eight setup coefficient vectors differ. Hold all words but the first copy of the chunk in an attaining slice fixed. For each of its eight digit planes the corresponding width-256 Hankel matrix applied to that digit vector must have a prescribed value. Taking their linear combination with powers of 16 shows that the same matrix on the underlying field words has a prescribed value. This uses the exact recomposition of [Stock.decompose](../StockSource.lean), without an independent-digit assumption. The probability is at most q⁻ˢ. Thus the expected product of the twenty absolute values is at most q⁻¹⁰ˢ by Cauchy and independence. Cauchy over the two guard factors now removes the f sum. By the Hankel count of tile there are at most 16q^(4s) choices of β at maximal rank s. The total cost is below 16/(q⁶−1)<2⁻¹⁸⁷.

The argument gives upper comparison for bounded tests, taking the rank failure at its actual probability. The reference retains Ω with its original marginal and A with its actual conditional law there, and supplies R and both late products independently uniform. The indicator of L1 passage may remain in the main comparison since it is determined by Ω and the prospective proposal. The hash error never used uniform slots after conditioning on the observations.

## Pricing the good candidate

Work through [near](near.md) for the root B₀ correction. Through [640,2560) choose a fixed linear section for T. After imposing at most 2558 scalar conditions for the pulled-back D₀ and upper A₀, correct B₀ on [256,1408) preserving these readings. The correction does not touch any of the low slots or later directions. The common failure cost is below 2⁻¹²⁹⁰. The following scalar budget is in addition to the big reduced equations and slot restrictions.

    d = 2558 + 3·511 + 255 + 2·511 = 5368.

This includes D₁, the two early formal B₁ slices, the first Y compression at the root and both B′ equations. Imposing B′ in full as a direction constraint works for every β simultaneously. The first 16 slots suffice for all remaining earlier compression directions. No value of A or of the two late readings enters this rank calculation.

For pricing failures only, apply the earlier Y comparison of [cut12](cut12.md) or its raw-only proof, before fixing S. This step requires **only** the 45 raw products, not the partial upper substitution. Equivalently use [plainhigh](plainhigh.md) with the additional 1533 equations of D₁ and both early slices on the windows starting at 32. The surplus of each pure sign is at least 2(26·1024−4091)−32768>12000. The varying opening and opening 109 are excluded on these windows. This comparison fixes enough data to compute B′ using the independent Y values and F. Drop the earlier rank indicators and use B₀ substitution at fixed first 256 slots, T,D₀,A₀. The prefix is independent of T on the underlying marginal. The first root Y compression has fixed multipliers given substituted B₀. The early B₁ maps use F, fixed by the prefix. D₁ is used as a direction map, not via a value. Keep the original candidate **maps** with the substituted Y values. The omission pattern and S are fixed indices at a prospective mask. Failure estimates need no value of S other than what is already used by earlier observations.

Use the complete eleven-plane groups of the T grid as in plainhigh, at density below two and at two bits per scalar pivot. In every test below the selected groups are internal to the tested row's raw strip. Vary their whole digits, including extra digits of the same groups. Distinct selected coordinate positions give independent linear variables for the rank calculation prior to restricting their alphabet. The two-sign estimate of [suffix](suffix.md) applies to the transpose on the varied positions since the mask multiplier is a unit. The remaining scalar constraints are imposed only after that estimate.

For each interior t=66,…,108 start with

    [16,254) minus [129,141), {151,152}, [184,195) except 191,
                    {218,219}, {2t,2t+1}.

Remove S as well. The deleted root-sensitive positions are those of [dshift](dshift.md). No other multiplier on the window changes during this variation. In particular the only possibly changing D₁ openings are t and 109, both avoided. Hold all other 109 reduced products. For a tested hₜ of Hankel rank x≥1024, even the smallest window leaves (101−36)x−d pivots. The count ≤4q^(2x) leaves at least 56848 bits before constant factors. Thus all interior ranks are below 1024.

Any two interior hₜ then agree. Their difference is a reduced functional, of rank 2048 or 1024 if nonzero. Rank 2048 is impossible by subadditivity. In rank 1024 its kernel consists of multiples of an irreducible of degree 1024. This is coprime to the homogeneous kernel generator for the first hₜ of degree <1024. The kernels span all degree-(n−1) forms by counting dimensions, using multiples of the product for their intersection. Hence the two symmetric matrix images intersect trivially, so the other hₜ would have rank at least 1024.

Test their common h at row 66. For fixed h the other 42 interior contributions are known in the dual and their reduced products need not be imposed as directions. Keep F and both endpoint rows as big equations. The anchor window now leaves at least 144−36 big positions per sign. For 85≤x<1024 the surplus is at least

    2((144−36)x−d)−64x ≥ 2184.

It remains to ensure both endpoints give that same h. There are at most (85·4)q¹⁶⁸ choices for h. For a discrepancy at row 109 write h₁₀₉=h+δ with δ a nonzero reduced dual supported at one sign or both, of rank r=1024 or 2048. There are at most 2qʳ choices. The Hankel image of h is disjoint from that of a single-sign δ by the same kernel argument. For two signs rank(h+δ) is at least 2048−84 by subadditivity. Thus the rank is at least r for a single sign and r−84 for two signs.

Use [16,128) minus S, retaining F and row 65, with at least 112−17−66=29 free positions per sign. The raw groups are internal and root-sensitive positions and the opening of 109 are absent. The other interior contributions are fixed as above. Finally test row 65 with row 109 now contributing the known h. Use [128,255) minus {130,131,218,219} and S, leaving at least 123−30−65=28 free positions after F. On the at most 25 root-sensitive positions listed above, impose on the increments the kernel of the Hankel matrix of h. This costs at most 25·84 scalar conditions fixed at h, and annihilates the entire row-109 contribution there even with arbitrary dependence of A₀,D₀. No other contribution changes under the variation except the tested term. The openings at 65 and 109 are excluded. Both endpoint tests therefore have surplus at least

    2(28(r−84·1_{r=2048})−d−25·84) − 32(r+168) ≥ 4264.

All counts over ranks, rows, sign choices, grid factors and proposal indices fit the margins. Including the earlier common losses, the rank-error budget on a prospective draw is below 2⁻¹²⁰⁰.

## Returning to the retained marginal

The earlier calculation bounds the excess on any test in [0,1] over the reference by 2⁻¹⁹⁰+2⁻¹²⁰⁰+16/(q⁶−1), including the guard failures. Take the reference to agree with the actual retained-data law on guard failures, adjoining free words there. The L1 first-passage weight depends only on Ω and the tuple, hence can stay in the main reference, and multiplies errors by at most 1.01 by [the selection bound](../../carry/argument.md). Both laws have the same mass. Their retained-data projections thus differ on bounded tests by at most that same amount. Replace the reference projection by the actual projection, keeping independent R, for a total loss below 2⁻¹⁸⁶. Trim the positive excess on the finite space of retained data and R and pull back the thinning to true paths. This gives the claimed nonnegative comparison. None of these projections asserts fresh setup on a prefix which is already determined.
