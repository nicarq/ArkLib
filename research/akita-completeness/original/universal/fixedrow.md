# Adjacent late products retaining a fixed row

**Which hypothesis disappears?** The comparison in [orbits](orbits.md) for one earlier and one later product extends to one earlier and **two adjacent later products of the same cohort**. It requires no native rank, exterior lift, common independent blocks or assumptions on the other products. In particular the shared late grid of [the two-list example](obstruction.md) cannot serve as the true comparison on these triples. This proves a marginal law. The full middle tail and the integral of [fourdraw](fourdraw.md) remain open.

Fix the request, query and a passing root proposal before setup as in [marginal](marginal.md). Use any one nonzero row F of X₁ at index below 64 and rows A,B at t,t+8 for 65≤t≤100. Each of A,B must contain all eleven big slots of at least one active native packet. The choices must be fixed before setup. One can instead omit F. Outside a common exclusion below 2⁻¹⁵⁸, for each such selection separately the joint submeasure of its T₁ values is dominated by the product of uniform big-ring elements. Thus independent uniform radix-16 grids suffice at density ≤1.001. The statement holds for each fixed earlier proposal. Restriction to the fresh passage events costs nothing for nonnegative marginal estimates. It does not preserve any other observation in the final comparison.

Use the [dual pair argument](dualpair.md) with the following additions. Here q=2³²−99 and D=2048. The script [fixedrow.py](fixedrow.py) checks the finite cases and constants.

## Local dimension after one more observation

On one sign let U be the span of the native rows whose packets touch A or B, n its dimension, W=U+span(F). Include F in all the fixed readings. For now test only

    B−λ A ∈ W for some λ≠0.

Choose the nine-column interval J at the first nine slots of one whole active packet of A. These meet slots 2 through 10 of one B packet, since 8·256≡2 mod 11. For the rank matrix stack A,B below W. Its rank on the relation is at most n+2. Its column span misses the two unit axes in the A and B positions.

If the native rank on this sign of the packets at J is r, scan columns outwards as in dualpair. Each new packet increasing native rank forces an additional independent column except for one [prediction](shiftcalc.md) at cost <2⁻¹⁸⁷. This remains true with F. The predictor uses F’s fixed coefficients. Its random product is used in the final integration and is not held in the prediction bound. The predictor deletes the row of the newly entered packet. Any expression in previous columns after deletion must hold on the deleted row too, or the span contains a unit axis. The boundary phases are distinct, so at most one new packet enters at a step. Hence the rank restricted to J is ≤r+2.

If either native packet on J increases rank over the other on either sign, expose the other first. The same argument applied to each of the nine columns of J predicts a linear combination with a nonzero coefficient at the current slot whenever no column rank is gained. Delete the row of the fresh packet throughout these predictions. The coefficients depend only on the other reading and fixed data. This gives rank nine outside the exceptions, impossible since r≤2. A zero other packet is included here. Thus on the relation, the two packets are active and proportional on both signs. The raw readings have the form x,y=Cx with x uniform and C a fixed unit in the big ring. This description is used on the original setup law before restricting to bad draws.

Now r=1. The restriction W[J] has rank ≤3, else the stack bound fails. At rank three the projection A[J] belongs to this fixed subspace. By three pivot slots and short sign injectivity that costs at most

    8^(3D) 8^(2D) / qᴰ < 2⁻²⁰⁰⁰.

Indeed the other two slots of the uniform A packet complete the entire packet and its digits recover x. It remains to handle a fixed space W[J] of dimension at most two.

## Solving for a slope using local columns

Represent W[J] in a row basis, with column vectors wⱼ of dimension ≤2. The following tests are chosen using these fixed vectors and C alone. A test uses an anchor set H of size 0, 1 or 2, an extra pivot k outside H and a further index t. The columns wⱼ for j∈H are independent, and wₖ,wₜ lie in their span. Thus the restriction of W to H∪{k,t} has exactly that rank.

Use one packet as source, the other as target, either way round. A nonzero slope permits inversion. Outside a pivot exclusion, the source digits on H∪{k} increase the fixed restricted rank by one. Indeed the source is uniform on a complete packet marginal, and failure uniquely predicts the remaining pivot slot from the anchors on one sign. The projection is injective on these short slots. Holding the other ten slots of the source packet leaves at most one candidate, costing ≤8^(10D)/qᴰ<2⁻⁴⁰⁹⁵. This count does not condition on the revealed target digits.

Consequently the source and target slots at the pivots determine the slope and the restricted W contribution, by solving on the sign. The source slot at t now predicts the target slot there, with short injectivity again. As in dualpair, expose the whole raw groups needed for both packets at the pivots and the source slot at t. The prediction fixes at least one digit per word in a target group outside the exposed set.

Choose two tests with opposite targets xᵣ and yₛ, using the group numbering 0,…,7 of [dualpair](dualpair.md). If their exposed sets are disjoint after reflecting the second by (i,g)↦(1−i,r+s−g mod 8), the two remaining scalar ranks sum to at least 256 by that duality calculation. So use a test with rank ≥128, fixed before setup. On its exposed readings the prediction fixes at least one digit of 128 independent field coordinates. The cost is ≤(2³²/q)²⁵⁶ 2⁻²⁵⁶. Each top digit value fixes a set of size ≤8¹⁰. A lower digit has at most 2²⁹ preimages since the interval fits in a full grid of size 2³².

The checker uses the following exhaustive split.

* If any two wⱼ at distance one or two are independent, take these as H. Each of the 15 choices admits a pair of tests.
* Otherwise encode wⱼ by zero or its projective direction, numbering directions by first occurrence. Two nonzero labels within distance two must agree. This leaves 1 pattern of rank zero, 511 of rank one and 383 of rank two, including the patterns with three distinct directions. For each pattern the checker finds a disjoint pair, allowing the two tests to use different anchor sets. A rank-one local test requires the extra pivot and prediction vector to be zero or parallel to that anchor. A rank-zero test requires both vectors zero.

The two comparison tests need no common set of pivots. Simultaneous rank failures of multiple tests are never charged using an independence assumption.

## Integrating the three readings

For each late row add its two native ranks on wholly contained packets. Choose the row with the larger sum h, breaking ties by index. Both sums are at least two. Each sign rank of either whole list is at most h−1, so W has dimension at most 2h+3 on each sign, counting four edge packets and F. Membership of the chosen larger row in W costs

    8^((2h+3)D) q^(−1024h) < 2⁻²⁰⁰⁰,

by pivoting on that sign and recovering all whole native readings, whose joint scalar rank is 1024h. The corresponding bound for the other row using only its own touched packets and F is as strong with its own h. The checker allows 2≤h≤48.

After the exclusions, integrate the larger product on directions fixing both lists of native readings, F's product and the smaller product. Surjectivity on each sign follows from the nonzero-slope and larger-row tests. Drop the joint indicators except for the smaller-row test in this nonnegative comparison. Integrate the smaller product fixing only its own native readings and F's product. Finally a nonzero F has a short nonzero entry, hence gives a uniform product. No assertion that all three vary freely after both native lists are observed is needed.

The arithmetic allows 65 choices including omission of F, 36 pairs, two signs, 256 predictions per comparison (nine inside J and at most 247 outside), three small dimension or membership errors, four pivot errors and one raw prediction. This is below 2⁻¹⁵⁸. Run `python3 -B fixedrow.py` after the checks of dualpair and shiftcalc.
