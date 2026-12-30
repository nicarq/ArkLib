# What even 155-column energy laws fail to determine

**Scope.** This is a counterexample to a method of bounding the surviving charge. It is a pair of abstract response laws on the fair sign cube. Neither is claimed to arise from an Akita input. In particular no earlier folds, setup, original gates or minimum-cost witness are inferred from a synthetic energy array. The real unrestricted estimate E[K] ≤ 4056/2¹⁵⁰ remains open.

Consider the following relaxation. Retain the actual price tables, the necessary two price inequalities U > T and B ≤ T, row feasibility, minimal ordered count, the sign-mean upper bounds, the sign scores and the combinatorial tests on the sign and auxiliary choice cubes. Drop the other gate restrictions, the connection to the earlier offsets and the simultaneous convolution equations on the letters. Use the full 855 optional bits of the auxiliary cube. A count in this model is called projected charge. The model isolates what information the retained inequalities themselves supply. An actual joint-law argument may use much more.

**Result.** Even exact joint energy distributions on every set of at most 155 columns, at fixed offsets and fixed support, can agree while one projected charge is zero and the other has mean at least **7792/2¹⁵⁰**. The endpoints all obey the improved mean caps with zero low excess. The score tests and repeated deletions do not erase the difference.

## Two sign experiments

Split the 512 columns into the 156 nonempty classes j modulo 156. Every class contains at least three columns. Assign one binary label to each class. Label one gives column energy 33000 and zero gives zero. The labels are uniform subject to even parity in the first law and odd parity in the second. Use the XOR of sign bit zero with each of bits 1 through 155 as the first 155 labels. The last label enforces the prescribed parity. The 930 original sign bits remain fair, and global reversal preserves the labels. The energies ignore the auxiliary support choices.

The same rates hold even for the six constituent cell energies. Give a high column two copies of each of 8000, 8000, 500 on its three planes. These values are possible at the level of the digit formula. On a single position take the low and middle digit arrays both equal to six except for a two at a weight-two site. Use high digit two on total weight 125 and zero elsewhere. A raw integer at a site is the low digit plus 16 times the middle plus 256 times the high. Its magnitude is at most 614 and its negation reverses all digits without a tie. One can choose the overall sign by sign bit zero. Physical columns use disjoint cells within each plane. The three planes at one position can use different labels. Multiply each of the three digit arrays by its own label before recombining the raw integer. The checker verifies all eight choices and both signs. These choices verify scalar digit consistency only. They do not construct a convolution of packed cells with 30 masks. The mean energy per column is 16500 and each low mean is 4000.

A set of at most 155 columns misses at least one class. Toggling an unobserved label bijects the two parity laws while preserving all observations on that set. Thus all the claimed marginal laws agree. In the even law the all-high configuration occurs with probability 2⁻¹⁵⁵. In the odd law it never occurs.

## Original prices and graph tests

Use the constant rounded offset 430 in the [direct tables](band_rows.md). With V₀ for the 80 first columns and V₁ for the other 432 put P(x) = 80 V₀(430+x) + 432 V₁(430+x). The [exact check](survivor_obstruction.py) gives

    B = P(583) = 244916049120,
    P(660) = 501450838336 > T = 499200000000.

Any missing class lowers the price to at most 498520059292. Thus U > T selects exactly the all-high configuration. There every distinct pair hits. The complete graph meets every row constraint, verified at all 1168 thresholds with either self column. At x = 1167 omitting every neighbor costs 10915293604432. Enabling a neighbor saves at most 21408345482. A row therefore requires at least 487 hits, regardless of how the minimizer is chosen. Fix a common deterministic minimizer on the all-high configuration. Its ordered charge is at least 512·487 = 249344. Dividing by 2¹⁵⁵ gives 7792/2¹⁵⁰.

## Why the remaining tests allow it

Every original column, pair or joint linear statistic of the energies is a function of 155 independent binary forms. In any fixed affine sign order the conditional label set is a uniform affine space. Each split either leaves that distribution unchanged or reduces its dimension by one. Hence at most 155 splits have nonzero differences of means. The one-step score is bounded by 1/2 since

    x − min(|x|, x²/2) ≤ 1/2.

Consequently every score is at most 155/2 < 129, including the actual-gap test. This reasoning applies separately to each tilt.

Fix a surviving candidate edge at the all-high configuration. Holding the first 156 signs fixed leaves 774 free signs, and all 855 choices are free. The resulting box meets all [deletion requirements](explorations/core.md) internally. On each tested fiber a binary polynomial isolating one point would restrict to the singleton indicator on a cube of dimension strictly greater than the degree allowance. Its full-degree coefficient is one by summing the values modulo two. There are at least eight other assignments at distance two. On 774 free signs the layers at distances 384 and 386 each have at least 2⁷⁵⁶ elements. On the first 854 choices the corresponding counts are at least 2⁶⁸⁰. Both layers lie inside the required distance ranges and represent the two residues modulo four. No first deletion from the box is possible.

Run `python3 -B diagnostics/survivor_obstruction.py` from original. It checks the price and graph arithmetic, cell values and distance counts and enumerates both parity laws at dimensions two through nine. The general parity, score and polynomial arguments above are written deductions.

## Consequence for the next estimate

A certificate using only the stated projected data has to admit the even law. Increasing the marginal order through 155 cannot fix this example. This does **not** establish that 156 columns are needed by a proof under the real folds. A test of just two columns that also reads the shared signed donor coefficients is outside this obstruction.

A concrete next step is to use the [mixed price difference](survivors/44.md) on actual affine leaves through X₂. Keep the full shared sign vector on one axis and the remaining setup image on the other. Bound both its mixed second moment and the additive price tail with the true donor rows. At residual rank zero the difference vanishes identically, so the additive sign-price tail on those leaves is indispensable. Begin there by retaining the simultaneous integer mask equations for all columns, including the high-price assignments. Neither the endpoint budgets nor the projection argument prices this tail.

## An actual sign constraint excludes both abstract laws

The following test works on the original prior before L₂ passage at every earlier history and actual support. Each [raw letter](sign_energy.md) is a sum of 930 independent signs with integer coefficients of magnitude at most 16. Write L, M and H for its three signed digits, using the extended high digit. **If nine or more coefficients are nonzero then every atom of (L,M) has probability at most 126/512.**

Fix all signs except nine with nonzero coefficients. Absorb their signs into the variables, so their magnitudes are integers from 1 to 16. A given pair (L,M) fixes Y modulo 256 and hence the sum of a subset of these nine magnitudes modulo 128. A residue family containing a set of size two through seven is a single exact sum level. Indeed that set and its complement each have sum at most 112. There is no second congruent sum in the possible interval. Strictly positive magnitudes make the level an antichain of size at most binom(9,4) = 126. Otherwise there are at most 20 subsets on levels 0, 1, 8 and 9 together. Average over the fixed signs. The argument uses no independence between letters.

Conversely, an atom larger than 126/512 forces at most eight nonzero coefficients and hence |Y| ≤ 128. If L = M = 0, then Y is a multiple of 256 and H must be zero. In fact the unconditional mean H² is at most 1/256 in the sparse case. H can only be one, apart from zero, and only if Y ≥ 120, which requires eight terms, all positive.

Apply this to positions 0 and 512. Their three planes belong to columns 0, 1 and 2. In either artificial law the event R₀ = R₁ = 0 has probability 1/4 > 126/512. On this event every letter at those positions has L = M = 0 by positivity of weights. Thus every such real letter would have at most eight nonzero coefficients. Their high digits would vanish on that event, whereas in both artificial laws column 2 has positive high energy simultaneously with probability 1/8. This is impossible under the true signed sums. Even a single shared-letter constraint missing from the projection can matter. It eliminates these two examples, not the unrestricted expectation.

[SurvivorAtom.lean](SurvivorAtom.lean) verifies the count for every family in one residue with nine magnitudes in [1,16], the sparse zero-residue implication and the budget comparison given the projected lower bound. The transfer to sign fibers and the two parity laws above are written proofs. The same Python command tests 4096 nine-tap coefficient vectors including 259 vectors whose subset sums reach or cross 128.

## Does imposing the atom cap repair the relaxation?

No. Keep the same parity labels. In an inactive column change each low and middle cell energy from zero to 960 by interchanging the magnitudes 2 and 6 in the active array. Leave its high digits zero. Use independent fair signs on the three digit planes, common across sites and independent of all labels. This can use sign bits 156 through 158. Each column energy is still a function only of its class label. The low and middle magnitudes at one site use two different classes and hence two independent labels. Including their two fair signs, each low and middle digit pair has maximum atom 1/16. Low means rise to 4480, still below 4928. The inactive energy 3840 has price index 77 before the offset. Missing a class gives U ≤ 498523267645 < T. The same two projected charges, the agreement through 155 columns, and all score and deletion checks persist. This rules out adding just the atom inequality as a solution.

There is a stronger constraint on **every actual raw letter**. Fix any earlier history and support. Write p, q, m for the sign probabilities of |Y| ≤ a, |Y| ≥ b and the open interval between, with b−a > 32. Then

    (b−a)² p q ≤ 2 m ∑ᵢ cᵢ².

Clip |Y| to [a,b] to get F. The variance equals half the expected squared difference of independent copies, which is at least (b−a)² p q. On the fair cube, four times the variance is at most the sum of the expected squared differences after flipping each sign. Indeed a nonconstant squared Walsh coefficient is counted once per sign in its index set on the latter side after division by four. Flip i changes F by at most 2|cᵢ|. Its difference can be nonzero only if at least one endpoint lies in the open interval, since |cᵢ| ≤ 16. The probability of this is at most 2m. Combining gives the claim, including when every coefficient vanishes.

At a site assigned high magnitude two when active the variant has p = q = 1/2 and m = 0 for a = 102, b = 410. Thus this particular realization again fails a real sign constraint even though its two-digit atoms pass. The prototype checks all mixed digit choices and 3072 reduced coefficient and interval cases. These inequalities constrain one letter at a time. Charging the simultaneous movement of the actual columns is still necessary.
