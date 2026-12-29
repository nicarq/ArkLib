# An obstruction to the fixed affine base and a direct alternative

The [affine base](affinebase.md) charges a spectral shift from rank on the chosen leaf and a fixed opening and image exponential allowance. For the input below, for **each** affine observation tree fixing X₂ as in that note,

    Pr[S and B_aff > .370] > .18.

This allows the menu of scores to depend on the chosen leaf. The probability statement is for each tree separately. It assumes the stated rank-based spectral rule and the fixed t, L_op and 150 of that score. In particular its aggregate .370 tail cannot supply the unrestricted conclusion. This lower bound concerns a sufficient statistic only. It makes no lower-bound claim on actual rejection. The last section gives an alternative for a fixed image vector which avoids both charges.

This is a written argument with [integer checks](affineobstacle.py) for the original [StockSource](../StockSource.lean), [StockFold](../StockFold.lean) and [sampler](../StockSampler.lean). All indices start at zero. Use D=2048, q=2³²−99, η=2³²/q, ρ=1.001 and big setup slots U[p] of length D. We use the two sign fields for the big and small rings in [marginal](marginal.md) and [grouped](grouped.md).

## A sparse layout

Packet a of T₀ occupies the eleven big slots starting at 16768+11a of X₁. At each row t=66,…,108 take packets wholly inside that row of 256 big slots. Select the first fifteen in even rows and last fifteen in odd rows, except take only the first eleven at 108. List them in increasing order as A[0:641].

For p=64b+s with 0≤b<10 and 0≤s<64 set

    i(p)=10s+((b+s) mod 10).

Give native row A[i(p)] a single constant-one multiplier at p. In row A[640] give the same multiplier at every p=ceil(256r/6)+1, r=15,…,59. All other entries are zero. Each such multiplier in row a is encoded by field value 128^(p mod 5) at coefficient D(512a+floor(p/5)). The positions in the last row are more than five apart. Take the Boolean ordinary query selecting j/5=260 and h=0. Slots 1300 through 1304 are empty.

The active T₀ readings are independent uniform big words since their sets of setup slots are disjoint. The first 640 readings in the list reveal exactly U[0:640] up to permutation. Every root proposal passes. At an active p the response equals the corresponding expanded root mask, so only radix-eight plane zero can be nonzero. The first 60 rows of X₁ are all nonzero with entries confined to even local columns. Rows 60 through 65 vanish. The opening and D₀ are zero. In the two terms of aQuotient the masks multiply exactly the same setup slots, so A₀ vanishes modulo q even for the last active row.

## The rank bound applies to all affine observations

Fix the root and L1 coins. Except with probability below 2⁻²⁰⁰⁰ over setup, the following holds simultaneously for all affine spaces through that setup on which X₂ is fixed. The scalar rank of the projection onto U[0:640] is at most **255**. Thus the T₂ image projection also has rank at most 255. No T₀-first requirement is needed. In the T₀-first order the rank is zero.

Work over one big sign field K of degree 1024. For radix-eight digit d write S_d for its sum over all q field elements, using the actual balanced representative. Direct integer summation gives

    14 S_d mod q = −21, 231, −819, −693 (seven times), 95

in order d=0,…,10. For one interior row t and any nonempty subset of its active T₀ scalar words, form a vector V of 256 big slots by putting −S_d at the selected words' digit positions and zero elsewhere. At least one entry projects nontrivially on K. After multiplying by 14 the entries have absolute value ≤819, with 2·819²<q, so the short-vector argument applies. For the prefix P₀=U[0:256] at the sampled setup, the probability of P₀·V=0 on this sign is q⁻¹⁰²⁴. The vectors are fixed by the subsets and layout. The union over all 43 rows and subsets costs at most 43·2^(15D)/q¹⁰²⁴ <2⁻²⁰⁰⁰.

Consider any such affine space with direction variables x over the prime field and prefix P₀+P(x). Every T₁ product is constant on it because all its radix-sixteen digits occur in X₂, with invertible packing. Each active T₀ scalar has an affine expression. In an interior X₁ row, group the nonconstant scalars by proportional nonzero linear parts α(x) over the prime field. There are N≤641D such classes. Regard the packed sequence of big multipliers on this row as the sum of its constant part and polynomial vectors D_α(α(x)) over K, interpolating each digit at the q prime-field arguments with degree at most q−1. The coefficient of degree q−1 in D_α is V_α as above. Indeed that coefficient is minus the sum of the digit values over the prime field, unchanged by any nonconstant affine reparameterization. Write W_α for the coefficient of degree q−2.

The product with P₀+P(x) has degree at most q and is constant as a function of x. Reducing by xᵢ^q=xᵢ affects only pure q-th powers and degree one. The reduced polynomial is unique by univariate interpolation in each variable. Its homogeneous part of degree q−1 gives the formal identity

    Σ_α α(x)^(q−2) [(P₀·V_α) α(x) + P(x)·W_α] = 0.

Every bracket vanishes separately. Here is the separation argument. Write n=q−1. Pair with a homogeneous polynomial f of degree n in the dual variables by applying its constant-coefficient differential operator. The pairing with α^(n−1) B is (n−1)! times the derivative of f at α in direction B. For one chosen α, take a product of squares of linear forms, one vanishing at each other class representative and nonzero at α. Its degree is 2(N−1)<n. Multiply by powers of a linear form nonzero at α and by one arbitrary linear form vanishing there to reach degree n. The other derivatives vanish and the selected derivative forces B proportional to α. Now fill the entire remaining degree by the nonvanishing form. The radial derivative is n f(α)≠0, forcing B=0. All factorials used here are nonzero in K.

Consequently every active gradient α belongs to the K-span of the 256 linear forms in P(x), since P₀·V_α≠0. This span has dimension at most 255 because T₁[0] is constant and its fixed X₁ row projects nontrivially. Prime-field vectors have the same rank after extension of scalars. All 640 desired slots are among the active readings of these interior rows, proving the assertion. Even a two-image witness would require rank 256. The three-image alternatives require still more. Thus the original affine score uses aⱼ=5500 everywhere on this event.

## The individual image means still have to be paid

For each i<290 let Eᵢ be the sum of the eight packed digit-plane energies of the actual product T₂[i]. Define all the formulas even on failed fresh draws. We will use only the following marginal bounds, with no independence between i.

    |E[Eᵢ]−38528| ≤ 1,      E[(Eᵢ−38528)²] ≤ 1124².

For the proof first use ordinary integer radix-sixteen digits of Z₁ in place of the field representative in the response part of X₂. These agree on passage, and the change costs at most 1.5·10⁻⁹ by the [early sign bound](../../carry/argument.md). We show the modified products individually have total variation distance below 2⁻¹⁰⁰ from uniform field products.

**Root suffix.** The entire B₀ formal product array can be replaced by independent uniform outputs of 511 field words per slice, keeping U[0:640] and all T₀ values, at cost below 2⁻⁸⁰⁰. Use the unused big setup slots in [640,1408), excluding the last active row's slots. Each of their 256-word chunks acts by formal polynomial multiplication on a column of eight T₀ digit chunks. Retain only chunk indices j with j mod 11<10. In slice r the native packet is 128r+floor(j/88). Each of the 2048 rows of the stacked column matrix has at least 2334 active entries. These entries are independent uniform low digits on the centered 32-bit grid. The grid extension costs η^(641D)<2. Exposing rows in order, the probability a given row lies in the span of previous rows is at most 8^−(2334−2047) by projecting onto its active coordinates and choosing pivots there. Thus full row rank fails with probability below 2⁻⁸⁰⁰. Full rank supplies arbitrary vectors of eight degree-255 polynomials by constant combinations of the columns. Multiplying the combinations by monomials through degree 255 spans all eight formal outputs. The unused setup slots are independent even after fixing T₀ and the first 640 slots. The subsequent root compression uses at most the first 32 big slots. Hence the stated replacement works for all variables needed below.

**Response rows 0–11.** For each row r and band b choose p=64b+s≥32 such that 64r+s is divisible by three and the eleven columns of packet A[i(p)] avoid the local X₁ columns floor(64r/3) through floor((64r+63)/3). At j=(64r+s)/3 require an active packet at this local column in some X₁ row t≥88. The checker finds at least four choices for every r,b. No such packet uses the first 32 slots. On the replaced law U[p] is independent of the entire multiplier row and the other setup entries in the band. Its sixteen local cells see the low digit of Z₁[j]. Except at cost <2⁻¹⁷⁰⁰ these cells are not all zero. Indeed condition on the other packets, compression prefix, substituted outputs and masks, leaving that packet random. It contributes only once at column j. Modulo two, the expanded L1 mask is a unit since its weight 31 is odd and X^D+1=(X+1)^D. Vanishing low digits prescribe the parity vector of that big slot. At least seven 256-word chunks there are nontop digits, giving at least 7·256 independent parity bits on the grid. Thus some multiplier is a short nonzero small-ring unit, giving the uniform product.

**Opening rows 12–15.** For rows 12 and 13 use s=0 and the first half of O₁ from X₁ row 0 or 32. For row 14 use s=48 and the first half from X₁ row 88. Its corresponding packet for U[64b+48] is in row 98, outside the sources 64 through 95. In each case the setup slot is free. A nonzero source row has some nonzero Boolean value in the first component of the opening, hence vanishing of its first half costs at most 12/q⁴ by multilinear evaluation in the extension field. Row 88 is nonzero outside probability q⁻ᴰ. For row 15 take s=33. Its setup slot's packet is in row 88, outside the sources 96 through 109. This odd slot never occurs in T₁[0:5] because those multipliers use only even columns. It also misses the first 32 slots. The local cells lie in the digits of the uniform T₁[0] and vanish with probability q⁻²⁵⁶. These are again independent-slot arguments on the substituted law.

**Raw rows 16–22.** Apply [grouped](grouped.md) to one product at a time. None of these rows is structurally zero because each contains a whole product from the nonzero fixed rows 0 through 59. Equivalently, for its linear raw reading of rank d≥1024 a lost output functional puts the projected short row in a fixed space of dimension at most d. A union bound costs at most q¹²⁸·33^(2d) q⁻ᵈ.

**Raw rows 23–28.** Put t₀=4+8(r−16). Use the active t in [t₀,t₀+8] intersected with [66,108]. All other touched products on row 23 are zero. Fix the native readings for the active t. Let S₀ contain every s for which a direct slot 64b+s was just fixed in some band. Keep all setup slots in the first 640 with these local indices fixed. The other slots remain independent. The extra native reading, if used, has no support in these bands.

On the surviving prefix columns the selected T₁ rows have full rank on both big signs except at a common cost <2⁻⁵⁰⁰⁰. For each r the checker chooses one column per active t to form a square minor. All columns used miss S₀ modulo 64, are spaced by at least three and have active packet entries in **every** selected row. The big entries of this minor use disjoint groups of original field words, since two slots at distance at least three cannot meet a common eleven-chunk group. Each entry has maximal sign atom at most ρ·8^(−7·256) by the low-digit count and short injectivity. A first dependent row gives the assertion on either sign. This probability estimate is taken before the native readings are fixed.

On full rank read all selected T₁ values, of total scalar dimension d. They were jointly uniform on this affine leaf. At a target band use only the surviving setup slots as possible pivots. The projected multiplier there determines h independent field words from these T₁ readings. Each local s outside S₀ contributes 256 such words when t₀+floor((s+4)/8) is active. For r=23 we have (d,h)=(6144,5120). Otherwise d=18432 and h≥12800. A lost small-ring functional forces the projected multipliers on these slots into a fixed space of dimension at most d, by restricting the pullback of the d readings to this band and a nonzero sign of the functional. At most d scalar pivots of the projected short array determine its h field words by unpacking. The price is at most q¹²⁸·33^(2d) q⁻ʰ <2⁻⁸⁰⁰⁰⁰. This is the same counting step as grouped, with only the surviving positions retained. This proves the individual uniform comparisons.

For the moments, Eᵢ≤8·14336 and its full digit grid has mean 38528 and variance 1258816. Extension of a uniform field product to the grid costs at most η¹²⁸. Its total variation from the grid is at most η¹²⁸−1. Include the representative and other errors above to obtain the two displayed bounds.

## Lower-bounding the auxiliary statistic

At each of rows 16 through 28, some complete T₁ product from an active source occurs in the row. Its uniform comparison was just proved or follows from a fixed multiplier. For each one of the 128 physical coefficient positions, that product supplies 128 packed values with independent grid letters, and each value has maximal atom at most 1/16. Outside mass below 2⁻³⁹⁰, every such coefficient varies across the cells of each of these thirteen rows. Restrict the L2 opening to prime-field points. At each position its output is the multilinear interpolation of those cell entries. A nonconstant coefficient becomes a uniform field word along a suitable axis except when its slope vanishes, with probability at most 9/q over the other axes. Thus any deterministic ceiling on one digit-plane energy is at least its mean, bounded below by

    (1−9/q)·224·((43/2)·2³²−99·64)/q > 4800.

The certified option already spends 5200 at its first index. Hence using u=104 and s=0 in the opening maximum always supplies at least 4800 on these rows and at least zero elsewhere after the e adjustment.

For tile z use just products i<290. There are four per tile for z<30 and five otherwise. Drop H and any row-29 energy. Put h=5500+224·1{10≤z<34}+4800·1{16≤z≤28}. The checker gives a positive slope a and intercept b for each type, in the order (n,w,h,number of columns,a,b) in SLOPES. In billionths,

    F(i) ≥ b + a(50i−h−4816n)

through all necessary indices. This uses the unrestricted response cap of affinebase.

For clarity, the resulting bound on a nontrivial leaf uses **conditional means**, not the realized energies pointwise. In the grid moment for each selection restrict to the uniform setup on that leaf with its dummy words. There are at most 255 retained forms. Each grid expectation dominates the corresponding conditional expectation divided by η²⁵⁵. In a column restrict both selections to the joint cutoff event, of conditional probability ≥1−2ρ·2⁻¹⁶⁰ at the first option. Apply logarithmic Jensen in each selection and the convex bound across the two. This pays the conditional mean of F at the upward-rounded lower energy (actual images i<290 plus h), divided by 10⁹ when using the checker units. Restoring the excluded mass costs at most 513·2ρ·2⁻¹⁶⁰ since the table is bounded by 513. Including the logarithmic density and cutoff costs after division by t, the loss is below .00001.

Let aᵢ be the slope for product i's tile and Z=Σ aᵢ(Eᵢ−38528)/Σ aᵢ over i<290. With c=Σ aᵢ/(512·10⁹), the uncapped score is therefore at least

    .3880143790 + c E[Z | L] − .00001.

This includes the fixed allowance in affinebase. The bound is uniform over the score choices on the leaf and exceeds .370 whenever E[Z | L]≥−550. Capping at one preserves this implication. By the marginal moments, positivity of the weights and conditional Jensen, E[Z]≥−1 and the second moment of E[Z | L] is at most 1124². Compute these conditional expectations on the ordinary affine partition before restricting to S, extending the tree on unused branches if needed. The one-sided variance bound gives probability at least 549²/(1124²+549²) for the indicated inequality. Subtract .0048 for the first two nontrivial fresh admission tests and 2⁻¹⁰⁰ for the other exceptions, leaving more than .18.

## When the images are already determined

On a pre-L2 observation where all images are determined, use their exact energies. There is **no need for the 150-bit charge, the opening log moment or the 5500 spectral shift** of the affine score. At each column use U directly, or use the soft table of [coverprice](coverprice.md) whenever its actual one- or two-plane test certifies it. This is a deterministic spectral computation and requires no rank. On the layout here even one fixed image i<290 per tile meets the one-plane test at every column on S except with mass below 10⁻⁹, by the marginal comparisons and the 2⁻⁴² grid price. Use U on failures instead of charging this illustrative probability.

Start each column at y=ceil((actual image energy + Hⱼ + binary ceiling)/50). For each certified opening tile use the options of coverprice with budget 7460000. Pay any nonnegative slope times this budget plus the sum over columns of the maximum of F(y+u) minus that slope times s. Use the chosen table in F. Minimize over slopes. For other rows use deterministic opening ceilings. Divide the total by 512 and add the original quadratic response term. The only exclusions are the high and certified-opening ones,

    512·2⁻¹⁶¹ + 30(144·81²/q⁸ + 24·10! η⁴⁰·2⁻¹⁷⁵) < .0048 · 2⁻¹³⁶.

For example, with every Hⱼ≤2200, certified or zero openings, the soft table certified throughout and actual image energy ≤4900n per column counting all 300 products, the pre-mask cost is below .337 by the integer checker. This shows how to bypass the specific obstruction. It does not establish this last set of conditions or a tail bound for the direct score.

Run PYTHONPATH="$U" python3 -B affineobstacle.py with U the original/universal directory, after the checks for affinebase and the cited estimates.
