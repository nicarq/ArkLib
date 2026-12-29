# Occupied rows and pairs of openings

This is an ingredient in removing the independence of T from (P₀,D) at L4. Require only T onto on big slots [640,2560) here. Fix the input and query before setup, as in [dshift](dshift.md). On the original law exclude less than 2⁻²⁴⁹ jointly for the two conclusions below. Both tests depend only on the root mask and request. They can be made before any signed argument. Run [rootlanes.py](rootlanes.py).

* At least 24 of rows 15 through 59 of X₁ are nonzero.
* For the prospective L1 point, consider the 128 lanes of each of those 45 rows in [Stock.openingEarly](../StockSource.lean). Among the 5760 lane polynomials, every nonconstant affine class misses more than 984 **nonconstant** lanes. Two nonconstant polynomials are in the same class when one is a scalar multiple of the other plus a constant over the extension.

The first statement also guarantees n≥24 in [activity](activity.md). The second lets us average pairs without imposing a condition on how the openings depend on one another.

## Counting on the original root law

Work on one of the 4096 prospective root attempts. Each mask takes 2¹²⁸ distinct equiprobable values by [Stock.rootMask](../StockSampler.lean) and [the colex argument](../early.md). Fix b positions to be deleted. The possible restrictions to the remaining u=64−b positions number at most

    min(2¹²⁸, Σ binom(u,i) binom(u−i,j) 2^(i+j)),

summing 0≤i≤31, 0≤j≤10 and 41−b≤i+j≤u. The checker bounds this by both 2^(128−.45b) and 2^(128−1.8b+4.4). Hence an affine system over the prime field of codimension c on the mask array costs at most

    min(2^(−.45c), 2^(4.4·1024−1.8c)).

Delete the pivot positions and use independence over rows. It suffices to check the tests on passing attempts. On these, the six radix-eight digits of each root response coefficient recompose to that coefficient by [Stock.admits](../StockSampler.lean).

On each big sign of [marginal](marginal.md), choose 1024 exterior columns of the native multipliers forming a basis. Across any chosen subsets of these two bases the corresponding sign components of the response, as a function of the root masks, have prime-field rank at least 32 times the sum of the subset sizes. Indeed expansion uses stride 32, and reduction at X¹⁰²⁴=±i gives 32 arbitrary coordinates per sign from each mask in the ambient linear space. The two sets of coordinates are independently variable since the lower and upper halves enter as a±ib. On a given sign select a square nonsingular minor on the chosen columns. The map from its mask variables is injective even before restricting them to their 32-dimensional subspaces.

By [Stock.foldParts](../StockFold.lean), the six digits of column k occupy big slots 6k through 6k+5 of X₁. The exterior columns occupy exactly rows 15 through 59. Each row touches at most 44 of these columns. If all but 23 rows vanish, on each sign at least 1024−23·44 of the selected columns vanish entirely. This gives c≥768. Include 2⁴⁵ choices and all attempts for cost below 2⁻²⁵⁰.

## Lanes in one affine class

Retain only columns with all six slots in one row. There are 42 per row and just 30 columns lost. At least 994 selected columns remain on each sign. Let sᵣ be the number remaining in row r, counting the signs separately, so sᵣ≤84. If xᵣ lanes in row r are omitted, retain in every column of this row the response coefficients with index 16i+h for each retained lane i and 0≤h<16.

For x=Σxᵣ the rank of this reading is at least 32·1988−42x. To see this, order rows by decreasing αᵣ=max(0,1−xᵣ/64). Let dᵣ be the incremental rank of the **full** rows of response coefficients on the retained columns in that order. Given all preceding full rows, the remaining homogeneous image on the present row is invariant under common signed shift by 32. Indeed this is multiplication of the expanded masks by X³², with the same action on the responses. Each parity of lanes is a single orbit of length 64 at fixed h. Thus each coordinate belongs to at least 64αᵣ of the 64 translates of the retained indices. A set of dᵣ independent coordinates is covered with that multiplicity, and all translated projections have equal rank. Hence the projected rank increment is at least αᵣdᵣ, also if only the earlier selected coefficients were given. On every initial segment Σdᵣ≥32Σsᵣ by the sign argument. Summation by parts gives the bound.

Each opening polynomial has twelve multilinear variables and Boolean table entries X₁[r,j,16i+h] in [−4,3], for 256 columns j and sixteen choices of h. Suppose some nonconstant affine class misses x≤984 nonconstant lanes. Keep every constant lane too. Choose two Boolean indices distinguished by the class and normalize one member there to zero and one. Every retained table has the form μᵣᵢ+λᵣᵢ W with W this common normalized table. The slope is an integer between −7 and 7, with zero allowed, and W takes prime-field values on the Boolean cube. There are at most 2²⁴ choices of indices and 16⁵⁷⁶⁰ choices for the slopes or omission marks.

At fixed choices recompose on every retained column. The common W contributes at most 3·42·16 parameters, since the list of 42 starting positions in a row has just three possibilities. Each parameter is the radix-weighted sum over the corresponding six entries of W at fixed h. The offsets contribute at most 5760−x further parameters. Therefore the affine system on the masks has codimension at least

    32·1988−42x−3·42·16−(5760−x) ≥ 15496.

The second counting bound including all choices and attempts costs less than 2⁻²⁵⁰. Neither counting argument conditions on passage or on an observed value of the response.

## Pair price for a point

Write Q=q⁴ and η=2³²/q. Use the opening convention of [rawlinear](rawlinear.md) with diagonal weights Dᵢ of [projectedmean](projectedmean.md), of sum .29376 and minimum .001448. Let M(t) be the exponential moment at t of the squared mean of 32 independent uniform letters in [−8,7]. For an average of squared lane means with nonnegative weights summing to one, assume the following hold at fixed X₁ before the fresh point.

* Every active row in 15 through 59 is included.
* Within each such row the normalized weight of lane i is at least Dᵢ/(71·.29376).

Other lanes, including zero fillers, may enter with any weights. Replace constant lanes for the upper bound by separate independent copies of the uniform-letter statistic. This is permitted by convexity since a constant lane has squared mean at most (4/32)², below the uniform expectation. Split any dummy weight into pieces of size at most p=.932 with distinct copies. Every genuine nonconstant class then has total weight at most p by the second conclusion and .068·71·.29376<984·.001448.

The vector of class weights is a convex combination of assignments p and 1−p to two different classes. Indeed a vertex of the capped simplex has at most one coordinate strictly between zero and p. Splitting each assigned weight proportionally among its class members, Jensen thus reduces an exponential at t≥0 to the two-lane case with these weights and distinct classes.

For two nonconstant polynomials f,g in different classes some two-variable Jacobian minor is nonzero. Otherwise choose a variable where the derivative of f is nonzero. Over the other variables write g=af+b with a,b rational functions. Vanishing of all minors forces every partial derivative of both a and b to vanish, by comparing coefficients in the chosen variable. The numerator and denominator degrees in each other variable are at most two, so both are constants. Indeed in reduced form as a univariate rational function each of numerator and denominator must divide its derivative, and the degrees are below the characteristic. This contradicts the class distinction.

Off the zero set of the minor, of mass at most 22/Q, the joint output measure is bounded by twice uniform. Fix the other variables and two target values. Write the equations as A(y)x+B(y)=C(y)x+D(y)=0 with affine coefficients. At a solution with nonzero Jacobian, A or C is nonzero and the derivative of AD−BC is the nonzero minor. Thus there are at most two such y values, with x determined. The single-output estimate off a set of mass at most 11/Q remains as in rawlinear. The same bounds apply if independent dummy copies are used, with their digit-grid law already uniform.

Consequently a log price is the logarithm of

    η⁴ M(pt) + 2η⁸ M(pt)(M((1−p)t)−1) + 33 exp(64t)/Q.

For the first term keep just the exponential of the first lane at pt. Multiply it by the second exponential less one for the joint estimate. The original single-lane price is available separately. This uses the full prospective point law, with later indicators dropped after the comparisons requiring them.
