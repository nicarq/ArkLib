# Two late products at distinct packet phases

Fix the request and ordinary query and a passing root proposal before the ideal setup, as in [marginal](marginal.md). Take distinct t,u in [65,109) with t−u nonzero modulo eleven. Suppose each X₁ row contains a complete active native packet. On a common submeasure omitting less than 2⁻¹⁶⁸ over **all** qualifying pairs, each pair of T₁ readings is dominated by two independent uniform big-ring elements. In particular this applies to every pair in a late cohort, at gaps 8,16,24,32,40. No native rank hypothesis is needed. The comparison is pairwise. It retains neither other readings nor the later passage indicators. Drop passage on nonnegative tests and pay (2³²/q)⁴⁰⁹⁶ to pass from field words to independent 32-bit grids.

Use D=2048, c=256, q=2³²−99 and R=F_q[X]/(Xᴰ+1). As in [marginal](marginal.md), the signs are the two fields with X¹⁰²⁴=±ι, ι²=−1. Projection onto either sign distinguishes short arrays because corresponding lower and upper differences a,b would satisfy a²+b²=0 modulo q. Thus any nonzero native slot is a unit, and an active native reading is uniform on R. We use [the original digit and product formulas](../StockSource.lean) and [fold layout](../StockFold.lean).

## One overlap

Order the two rows A,B so that their phases advance by d∈{1,…,5} from A to B. The packet in local column j of row t has index floor((256t+j−16768)/11) at nonnegative numerator, with slot given by the remainder. The negative part is fixed. Set L=11−d. In a complete active packet of A take its first L columns J. The other row supplies slots d,…,10 of one packet there, or only fixed entries. One can equally use the last L columns of a complete active B packet. Make one choice before setup.

Pad A,B by zeros to native width. On either sign let W be the fixed span of the native multipliers of all packets touching the two rows, of dimension n. We exclude

    B − λA ∈ W     for some nonzero λ on that sign.

For this exclusion only one complete active packet in the pair is needed. Write S for the matrix of a basis of W followed by A,B. On this relation rank S≤n+1, and its column span contains neither unit axis at A or B.

Start with J and its packets, of native rank r on this sign. Scan the columns to the left in reverse order, then those to the right in forward order. Each step meets at most one new packet since the phases differ. When this packet increases native rank, the new column must increase the span of all earlier columns except on a test of probability ≤2⁻¹⁸⁷. Indeed delete the row receiving the packet, and choose coefficients expressing the column by the preceding columns in this smaller matrix, abstaining if impossible. The coefficients use only earlier readings. If such coefficients exist they must also work in the deleted row on the relation, as a discrepancy supplies a forbidden axis. This predicts the new slot, ruled out by [the adaptive prediction estimate](shiftcalc.md). The predictor never uses λ. Thus

    rank S[J] + n − r ≤ rank S ≤ n + 1.

If a packet in J increases native rank on either native sign over the other alone, expose the other first and apply the same test at each column of J in order, deleting the row receiving the fresh packet. This includes a fixed or zero other row. The predicted linear combination of fresh slots has coefficient one on the current slot. No earlier fresh slot enters the choice of coefficients. Then rank S[J]≥L≥6 contradicts r≤2. Together the two scans use at most 256 tests on the chosen comparison sign.

Hence both packets are active and proportional on both native signs. Their readings are x and y=Cx, for a uniform x in R and a fixed unit C. This deterministic relation holds before the tests. In particular r=1 and rank S[J]≤2. If W[J] has rank two, A[J] lies in that fixed space. At two slot pivots there are at most 8^(2D) choices and the projection recovers the entire short array. It determines at least four complete c-word groups of x by recombination, costing ≤8^(2D)q^(−4c)<2⁻²⁰⁴⁷⁹. Thus W[J] has rank at most one.

## Learning the two coefficients

Take a fixed nonzero vector w spanning W[J], using the first coordinate vector when this space is zero. Number J from 0 through L−1 and fix j with wⱼ≠0. The relation on J requires

    B = λA + βw

on the comparison sign. At two pivots j,k with k≠j the readings of the four slots determine λ and β unless Aₖwⱼ=Aⱼwₖ. This exception costs <2⁻⁴⁷⁰⁰ per k. Indeed enlarge x to independent uniform low radix-8 digits and independent uniform top digits in [−2,2], at density (5·2³²/(4q))ᴰ. Given slot j, the equation prescribes slot k by short injectivity. It contains at least 7c low digits. With the coefficients learned, either slot at any other column determines the opposite slot, since λ≠0 and the sign projection distinguishes short arrays.

## Two conditional ranks

The 16 groups are the eight consecutive c-word groups each of x and y. For a set F of groups let h(F) be the scalar rank of those raw words as functions of x. Write r(F,z)=h(F∪{z})−h(F). Given the groups in F, some r(F,z) scalar words in group z are independent uniform field words. This statement uses the original uniform x, with no conditioning on a successful test.

For group z=(x,r) and z′=(y,s) define τ to exchange x,y and send each group index i to r+s−i modulo eight. If F avoids z and τ(G) is disjoint from F∪{z}, then

    r(F,z) + r(G,z′) ≥ c.

Indeed write F as groups U of x and V of y. Then

    h(F) = c|U| + rank C[V,Uᶜ]
         = c|F| − D + h(τ(Fᶜ)).

The middle matrix uses scalar row and column indices, with C denoting multiplication by C. Its transpose has the same rank as the submatrix on the reflected, interchanged sets. To see this, its entry at p,q is the coefficient at p−q with the negacyclic extension. Replace the indices by K−q,K−p for K=c(r+s+1)−1. The difference is unchanged. Reducing indices modulo D introduces only row and column signs. This reflects groups as claimed and reverses positions inside them. Subtract the identity at F from that at F∪{z}. This gives r(F,z)=c−r(τ((F∪{z})ᶜ),z′). The latter conditioning set contains G, so the inequality follows by rank submodularity.

## Choosing the two predictions

For a test on side i=0 for x or i=1 for y choose pivots j,k and another column t in J. A slot at column t on side i consists of the eight chunks starting at 8(t+id). Chunk m contains digit m mod 11 of all c words in group floor(m/11) on that side.

Include in F every group needed for the four pivot slots. Also include every group for the opposite slot at t, optionally omitting one group that is not already required by a pivot. Guess all missing digits of that slot at cost ac bits where a is three times the number of omitted chunks. The relation then predicts the slot at t on side i. Choose one of its groups z outside F. For each word there let p be three times the number of predicted lower digits plus two if the top is predicted. For a uniform field word the price of these predictions is ≤η·2⁻ᵖ, with η=2³²/q. If the top is absent use the centered 32-bit grid. With the top specified, each unprescribed low digit has at most eight choices. Condition on F alone and use the independent scalar words in z. After the union over guesses this costs

    ηᶜ · 2^(ac − p r(F,z))

for the relation off the pivot exception. A prediction can abstain on inconsistent data.

Take one such test on x and one on y, using group sets F,G and target groups z,z′ satisfying the rank inequality. Allow different k and t. With the second price and guess cost denoted by p′ and a′ the larger exponent saving is at least

    c · (pp′ − ap′ − a′p)/(p+p′).

Indeed weight the two savings by p′/(p+p′) and p/(p+p′). Both bounds apply to the same relation. No multiplication of the two probabilities is used.

[dualpair.py](dualpair.py) enumerates just these finite choices. The minimum over j of the best factor multiplying c is

| d | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| factor | 45/8 | 187/28 | 24/7 | 30/13 | 187/28 |

Thus the relation costs <2⁻⁵¹¹ after the preceding exclusions, using ηᶜ<2. There are at most two pivot exceptions, since all tests used are chosen independently of the readings. This calculation concerns the original marginal x,y=Cx. The rank test on J used only one projected sign.

## Returning to the pair

Both original rows now have a complete active packet. For each take the sum of the two native sign ranks on its complete packets. Choose the row P with larger sum H≥2, breaking ties in advance. On each sign n≤2(H−1)+4≤3H since at most two partial packets touch either row. The probability P lies in W on a specified sign is at most

    8^(3DH) q^(−1024H) < 2⁻²⁸⁶⁷⁰.

Indeed use at most 3H slot pivots in the fixed span, recover the entire short row from those projected slots, and recombine the complete packets whose joint scalar rank is 1024H. For the other row Q apply the same count on its own marginal with only its own touching native readings and its own rank sum.

Observe all native readings touching the pair. On the good leaves P is independent of W and Q modulo W on each sign, in the sense that P does not belong to their combined span. The nonzero slope exclusions and the separate test of P give exactly this statement. Hence the product with P is uniform over R even given the product with Q by the affine setup law. Integrate this free product first on any nonnegative test. Drop every indicator except the good test of Q on its own marginal. Integrating the second product there gives the independent uniform upper bound. This ordering does not require Q itself to remain free on both signs after observing the union.

Intersect these good events for all qualifying pairs. The checker verifies that the total deletion is below 2⁻¹⁶⁸, using even the larger count of 946 pairs and the bound

    946 · (2(256·2⁻¹⁸⁷ + 2⁻²⁰⁴⁷⁹ + 2·2⁻⁴⁷⁰⁰ + 2⁻⁵¹¹) + 4·2⁻²⁸⁶⁷⁰).

For gaps divisible by eleven the phase argument does not apply. Repeated identical native rows can then produce the very same two products.
