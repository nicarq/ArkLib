# Retaining two fixed observations at the adjacent late pair

Use [dualpair](dualpair.md), in particular at gap eight, which has d=2. For d=1,2,3 the same common price 2⁻¹⁶⁸ allows up to two additional fixed big equations per sign, specified before setup. Their original joint law is retained independently of the two comparison products. Use one fixed list per pair. The local argument below handles any fixed subspace of dimension at most three on the overlap.

## At most four pivot columns

Include the extra equations in W. In the scan the native ranks r,n are unchanged. The upper bound on rank S is now n+3, so rank S[J]≤r+3. A fresh packet on the initial overlap still contradicts this, since L≥8 and r≤2. The same proportional pair x,y=Cx remains. Then r=1 and rank S[J]≤4. Exclude rank W[J]=4 by the same pivot count, now at most 8^(4D)q^(−4c)<2⁻⁸¹⁹¹. Write H for a row basis of W[J], of rank at most three.

Order the first four columns as 0,1,2,3 for d=2,3 and 3,2,1,0 for d=1. Choose the least m in 1,2,3 for which the first m+1 columns of H have rank at most m−1, using m=4 if there is none. The first m columns then have rank exactly m−1. Their span contains the next column for m<4, or all columns for m=4.

On the relation B=λA+βH the first m slots of both rows thus determine λ and the contribution βH at all columns used below. Indeed take the nonzero dependence among these m columns of H, and apply it to both A and B. The denominator on A vanishes with probability below 2⁻⁴⁷⁰⁰, since it specifies one slot from the others as in dualpair. The same m pivots are used for both tests.

## The two tests

Each entry gives (column,group) predicted on x, then (column,group) predicted on y. The other slot at each test column is needed as input.

| m | d=2 | d=1 | d=3 |
|---:|---|---|---|
| 1 | (1,1) (1,2) | (2,1) (2,2) | (1,1) (1,3) |
| 2 | (2,2) (2,3) | (1,0) (1,1) | (2,2) (2,4) |
| 3 | (3,2) (3,4) | (0,0) (0,0) | (3,2) (3,5) |
| 4 | (4,3) (4,5) | (4,3) (4,4) | (4,3) (5,6) |

Permit guessing required chunks even in the pivot slots. As in dualpair, condition only on the exposed raw groups. Take a union over guesses without conditioning on their correctness. Let p,p′ be the two predicted prices per scalar word. Index the required groups of each test so that its target becomes index zero and the reflection τ of dualpair identifies equal indices between the two tests. For target group r on side i, group g on side h uses the index

    ((1−2i)(g−r) mod 8) + 8·1{h≠i}.

For each test count three bits per required chunk at each index, including all pivot slots and the opposite input slot. Write the two cost arrays as v,w. Guess all required chunks at index zero in both tests. At every other index guess in the test giving the smaller weighted cost, exposing the group in the other test if needed. The exposed sets now satisfy the disjointness requirement. The same two-rank inequality saves at least c times

    (pp′ − p′v₀ − pw₀ − Σ_{k=1}^{15} min(p′vₖ,pwₖ))/(p+p′).

[threeanchors.py](threeanchors.py) checks that this is at least one before multiplication by c. The four values at d=2 are 15/13, 10/3, 2, 9/4. This bounds the relation by 2⁻²⁵⁵ after the preceding exclusions.

Finally the full-span dimension in the last step of dualpair is at most 2H₀+4≤4H₀ for the larger combined complete rank H₀≥2, including the extra equations. The other row on its own marginal has the same bound with its own rank sum. The individual prices are therefore below 2⁻¹⁶³⁸² per sign. Integrate both free products in the same order while retaining the additional equations, then drop the last good indicator to recover the original marginal of those observations. The checker includes the common sum.
