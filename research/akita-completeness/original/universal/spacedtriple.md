# Three consecutive late readings on spaced columns

[The fixed-line corollary](globaltriple.md#corollary-using-the-fixed-line-estimate) now covers the remaining overlap below without retaining an earlier equation. It still requires a complete active packet in each row.

Use [the original fresh law](outputlaw.md) for a fixed request and ordinary query. Fix any passing root proposal before setup. For t=65,…,92 take the three T₁ readings at t,t+8,t+16. Require a complete active native packet in each of the three multiplier rows of X₁. Consider only the words that give one group of [the spaced middle calculation](steppedmiddle.md). The following test provides a three-reading comparison for these groups whenever the indicated overlap exists. The earlier estimate uses only pairs. It does not control the full middle moment or preserve a separate early reading.

Number the three multiplier rows 0,1,2. In row 0 choose any complete active packet before setup. Let J be its first seven columns in that row. In the other rows these columns are slots 2 through 8 and 4 through 10 of one packet each. Write X,Y,Z for the three underlying raw T₀ readings. On either big sign let W be the span of the native multiplier rows of **all** packets touching these three X₁ rows, including partial packets. Write W[J] for the restriction to those same column indices. Define a remaining case by the conjunction

* All three J packets are active and have native rank one on **each** sign.
* On **each** sign W[J] has dimension exactly one.

If any choice of J avoids this remaining case, on a common submeasure losing less than 2⁻¹⁵⁷ the three selected outputs are dominated by independent uniform field words. The submeasure works simultaneously for all qualifying triples and groups, with a separate marginal conclusion for each. The cost of extending any one triple to the 32-bit grids is below 1.001. The remaining case can occur. For example, give every native packet one identical nonzero multiplier row, with a one at every position. This is encoded by repeating the base-128 integer with five digits one at the corresponding constant coefficients. The entire setup need never be exposed in this proof.

All notation for slots, signs and short injectivity is as in [dualpair](dualpair.md). The [arithmetic checker](spacedtriple.py) uses [sixcolumns](sixcolumns.md).

## A test for a relation using all three rows

Write A,B,C for the three rows of slots, padded to native width. On a sign chosen before setup we rule out

    a A + b B + e C ∈ W,    abe ≠ 0.                         (1)

Let S stack W,A,B,C on the comparison sign. Write n=dim W and let r be the native rank of the three packets on J on this sign. On (1) the column span of S contains no unit vector of one of the three final coordinates. Apply the outward scan of [dualpair](dualpair.md) from J. Phases 0,2,4 are distinct, so at most one new packet occurs at a step. An increase in the native rank forces the new column to increase the span except at a test costing 2⁻¹⁸⁷ by [shiftcalc](shiftcalc.md). In detail, delete the row with the new packet and try to express the column using earlier ones. If the attempt fails there is a rank gain. Otherwise, on (1) any coefficients that work also predict the new entry since a discrepancy would give a forbidden unit vector. A first encounter has no earlier slots of that packet. Consequently

    rank S[J] ≤ (n+2)−(n−r) = r+2.

If one J packet increases rank over the other two on either native sign, fix the others and scan the seven columns of J in order, deleting the row of that packet. The same argument predicts a nontrivial combination of its slots from the other two packets if there is no gain. Thus off seven such tests rank S[J]≥7, impossible since r≤3. The local scan and the outward one use at most 256 tests together.

In all remaining situations active native rows are nonzero on both signs by short injectivity. A fixed nontrivial combination of the slots of a uniform raw packet has atom below 2⁻⁴⁷⁰⁰. This follows by predicting one slot from the others as in dualpair.

### Two active packets or a second native direction on both signs

If exactly two J packets are active they must be proportional on both signs. They give a uniform raw packet and a fixed unit multiple. The inactive digits vanish. The six-column proof of [sixcolumns](sixcolumns.md) now applies locally, with offset two or four. Indeed the stack rank is at most three on J and (1) is a relation with two nonzero coefficients there.

If all three are active, without a rank increase over the other two the native sign ranks can only be one or two. On a rank-two sign every pair is independent. Thus if either sign has rank two, for any two of X,Y,Z, the second has a fresh sign given the first.

Suppose first both have rank two. If W[J] has rank at least three, use three fixed independent rows and the rows of X and Y on J. Except at one single-packet test and one [shiftcalc](shiftcalc.md) test, the five rows are independent, contradicting rank S[J]≤4. Otherwise fix Z. Conditional on Z we still have X uniform and Y=U X+V with U a fixed unit. Indeed every pair of raw packet rows is independent on both signs and the triple has rank two there. By (1) the digit rows from X,Y are proportional with nonzero slope modulo W[J] and the digit row of Z. This fixed space has dimension at most three. Use [threeanchors](threeanchors.md) at d=2 on the first five columns. Its rank calculation is unchanged by V since the direction matrices are the same. Its bound of 2⁻²⁵⁵ plus the pivot exception applies.

### Both native ranks one with W[J] of rank at least two

Choose such a comparison sign. Two fixed independent rows of W[J] together with A,B have rank at most three. Each of A,B avoids the fixed two-dimensional space outside a single-packet exception. Thus the two are proportional with nonzero slope modulo this space. Again the local six-column argument at offset two applies.

## A rank gain under shifting

For the last two cases use c=256. Let H be the linear support of the three raw packets in scalar coordinates. Its dimension is 12c in the mixed case (native ranks one and two) and 8c when both native ranks are one. Simultaneous negacyclic shift of the three raw readings preserves H because it can be made on all setup inputs. The law is uniform on H.

Use the eight groups of c consecutive words of each reading as in dualpair. For a set F of groups denote by h(F) the scalar rank of the coordinate functionals on H, and by F+1 the set shifted one group within each packet. If F meets every packet and contains at most dim(H)/c−1 groups then

    h(F ∪ (F+1)) − h(F) ≥ c.                                (2)

Use first the shifts by one **scalar word**. The span of the initial functionals and their first k shifts grows by at least one at every step until it has full dimension. Otherwise it is invariant under the shift, and all shifts of one word per packet give all coordinate functionals. The first c shifts lie in F ∪ (F+1) as each initial group consists of c consecutive words. This proves (2) and the same assertion with −1.

### Predicting one group

On J label the columns j=0,…,6 and the three rows i=0,1,2. Slot (i,j) occupies chunks 8(2i+j) through 8(2i+j)+7 of its packet, where chunk b is digit b mod 11 of raw group ⌊b/11⌋. Each chunk has c digits.

In one test choose a set of columns, one of its slots as target and one of the target's groups y. On (1) the target slot will be determined by the other slots on those columns outside the exceptions specified below. For a set F excluding y, expose its raw words and guess every required chunk outside F for the other slots at three bits per digit. Write g for three times the number of guessed chunks. Count p bits in the target from y, three per lower chunk and two for a top chunk.

With R=h(F∪{y})−h(F) the price for a correct prediction on (1) is at most

    (2³²/q)ᶜ 2^(cg−pR).

Indeed R scalar words in y are independent uniform field words conditionally on F. Within each word on the grid, the ten lower digits are independent uniforms and the top has four equiprobable values given those digits. Use short injectivity and sum over guesses without assuming them correct. The exponent pR−cg will exceed 200 in at least one test. All choices of tests, including that of the large rank gain, are made on the fixed input before any random observations.

### Unequal native ranks

Use the rank-one comparison sign. Then rank S[J]≤3. If W[J] has rank at least two the two fixed rows and A,B contradict this by the same fresh-sign argument as above. Otherwise choose a single spanning row w of W[J], allowing w=0. In each test use four columns. On their restriction, require that w does not have support exactly the singleton target column. Given the two nontarget rows, their values together with w on the three nontarget columns have full possible row rank except for two tests. Indeed disregard w if identically zero on the four columns. The first nontarget row increases rank outside a single-packet exception. The second has a fresh sign and increases rank except at cost 2⁻¹⁸⁷ by shiftcalc. Apply these bounds to the unrestricted readings. Thus (1) determines the target row as a linear combination of those rows on the four columns, by solving on the other three. The predictor can abstain on inconsistent guesses.

Use the first nine tests in the following table. Each lists the first column j, the target column t, row i and group y in that row, then an index shift d. For the last three tests use only three columns starting at j.

| Test | j | t | i | y | d |
|---|---:|---:|---:|---:|---:|
| a | 2 | 5 | 2 | 7 | 4 |
| b | 0 | 3 | 1 | 4 | 6 |
| c | 3 | 6 | 0 | 5 | 4 |
| d | 3 | 6 | 1 | 6 | 4 |
| e | 1 | 4 | 2 | 6 | 5 |
| f | 0 | 0 | 2 | 2 | 5 |
| g | 1 | 1 | 0 | 0 | 4 |
| h | 3 | 3 | 1 | 3 | 2 |
| i | 2 | 5 | 0 | 4 | 5 |
| j | 2 | 4 | 2 | 6 | 4 |
| k | 1 | 3 | 1 | 4 | 5 |
| l | 4 | 6 | 0 | 5 | 3 |

Start with groups (0567,0167,012) in X,Y,Z respectively. For each of the 128 supports of w the checker finds a usable chain among abc, adc, ebc, fgh, abi. At a step take F to be the current groups **minus d in their indices**, modulo eight. Add y+d on the indicated row to the current groups. All predicted groups are new. By shift invariance this operation increases the rank of the current set by exactly R. The result contains the initial groups shifted together one step forward or backward. By (2) the three gains sum to at least 256. But if pR−cg≤200 in all steps their sum is at most ∑(cg+200)/p. For the five chains these upper bounds in order are 950/9, 428/3, 1234/9, 1575/11 and 2228/9. Each is below 256.

### Both native ranks one with W[J] zero on some sign

Use this sign. In each of the three final tests we need the two nontarget digit rows to be independent on the two nontarget columns. Their raw packets are related by a fixed unit. For a dependence with nonzero coefficients apply the two-prediction argument of sixcolumns to just that two-column support. After shifting to the first nontarget packet the respective offsets and supports are (2,23), (4,12), (2,67).
The factors are 2, 1 and 36/11, each saving at least c bits before density. A zero slot costs below 2⁻⁵³⁰⁰ as in sixcolumns. Outside these exceptions (1) determines the target from the other slots. Use (567,07,01) with chain jkl. The same rank argument applies with ∑(cg+200)/p=1618/9<256.

## From one free sign to three marginal grids

For any qualifying triple fix the comparison sign and one qualifying J before setup. Combining the preceding estimates, (1) has probability below 2⁻¹⁷⁸. The checker allows 260 shiftcalc tests, three local six-column prices, four single-packet tests and 2⁻¹⁹⁹ for the rank gain. This bound is on the unconstrained marginal before later admission.

Fix every touched native packet. On the complement of (1) at least one of the three rows is outside the span of W and the other two on the comparison sign. Indeed if every row participates in some relation, the relation space cannot be covered by three proper coordinate hyperplanes over this field. The corresponding product is uniform on that sign given the two other products and the opposite sign. The free index may depend on all the touched packets.

The spaced group consists of the 16 physical cells at each selected k=(28+8(t mod 8)+i) mod 64, for i=0,…,7 on one side of the wrap and k in one residue class modulo three. By [StockSource.decompose](../StockSource.lean), width 128 and eight planes read exactly the c words in group i of each raw T₁ output. The selected i are distinct modulo four. In a single free big sign the first 1024 words vary freely and the second 1024 vary by the same increments multiplied by a nonzero scalar. Thus **every selected word of the free output is uniform jointly**. This is why only one comparison sign was required. The conclusion does not assert uniformity of the unused positions.

Let μ be the prior law of the three restricted outputs, π the independent uniform law and Pᵢ the operation on measures replacing coordinate i by a fresh uniform coordinate. On every good native fiber one Pᵢ fixes the conditional law. Thus ∏(1−Pᵢ)μ comes only from the discarded fibers. On any event its absolute value is bounded by 4·2⁻¹⁷⁸ because its expansion has four positive and four negative terms. Each pair marginal is within 2⁻¹⁶⁸ of product in event distance by dualpair, using the submeasure in that result and then restoring the lost mass. The same holds for singletons. Expand

    μ−π = ∏(1−Pᵢ)μ + Σᵢ(Pᵢμ−π) − Σᵢ<ⱼ(PᵢPⱼμ−π).

Event distance is therefore at most 4·2⁻¹⁷⁸+6·2⁻¹⁶⁸. For each triple and group trim the underlying prior by min(1,π(x)/μ(x)) at its observed tuple x, taking the minimum of all these factors for a common submeasure. The loss is at most the sum of the positive excesses. There are at most 96 comparisons. Extending the retained field grids to independent word grids next costs at most (2³²/q)^(9c). For nonnegative tests later passage indicators may be dropped. A future application retaining earlier readings would need a joint version of this argument.
