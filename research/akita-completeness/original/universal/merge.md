# Merging response, opening and both raw ranges by relative ranks

Work in the original Stock.reached law with any fixed input, ordinary query and passing root mask. No native rank, setup lift, regularity of the query or independence between earlier product readings is assumed. This gives a **conditional sufficient rank test**, not a probability bound on its prerequisites. It covers the 290 T₂ products from X₂ rows 0,…,28, with simultaneous use of early and late raw rows, the mixed opening row and responses. The same seven groups as together.md work, as do other partitions keeping whole tiles together. There is an explicit reason why the completely unrestricted independent-grid conclusion fails for the original seven groups at rank one.

## A forced equality between two nonzero responses

Use only native block 0. Give columns 8 and 40 the constant polynomial 1 and take all other entries zero. This is a legal coefficient input: in the corresponding two five-column groups set the constant coefficient to 128³ and 1 respectively, with the other coefficients zero. Its native rank is one on each big sign. Take the ordinary Boolean query selecting h=1 in Stock.openingEarly, for instance set coordinate zero to one and the rest to zero. Every E₀ opening is zero. The unexpanded root mask on block zero has 31 entries of magnitude one and ten of magnitude two. Thus Z₀ at these two columns consists of identical copies of the expanded mask, which fits in the low base-eight digit and passes the root interval check.

In X₁ row 0 the two six-plane strings are therefore at local big slots [48,54) and [240,246). No other fixed row contributes. The sole potentially nonzero T₀ packet lies in X₁ row 65 at [128,139), since all zero packets have zero digits. On row 109 every remaining suffix cell is in [128,195), by StockFold.suffix and the actual lengths. Consequently the whole vectors of 110 X₁ multipliers at c and c+192 agree for c=42,…,63. They are zero except at c=48, where just the row-zero multiplier is nonzero.

The L1 response at these two copies is the same and is nonzero. It is the product of two expanded nonzero short masks modulo X^2048+1, both units by the signed-pair test of repeated.md. Its coefficients have magnitude at most 62. On every L1 success its digits are therefore nonzero as a vector. The 64 big slots of X₂ row 2 and row 11 read identical planes of these columns because the difference of row starts is 9·64=3·192. The entire rows are equal and nonzero after invertible packing. This equality is independent of the shared setup, including the suffix. In particular for b=2,3,

    T₂(2,b) = T₂(11,b).

Both products in each pair belong to group 6 of together.md. On an independent uniform field reference even one equality has mass q⁻¹²⁸. Thus an unmodified joint domination for all nonzero rows of this group would have to discard essentially all reached mass. The root always passes here, and the L1 and L2 exhaustion budgets of carry/argument.md are far smaller than one. This is a limitation of that comparison, not of the honest proof. The two rows have different tiles separated by 26 modulo 64, and consecutive eight-tile groups separate them. A second option is to treat them as two occurrences of the same retained reading.

## Base observations and test

Fix the point and proposal tables. Expose an affine root leaf C determining the required fixed multipliers. It suffices to observe T₀, the upper setup product with Z₀, formal B₀ and D₀, then both compression stages in their original order as in together.md. This fixes X₁, the selected L1 mask, response, opening and consistency, but no T₁ values are separately required. At each step the coefficients are known from previous readings. Unreached leaves can be ignored. The remaining setup is uniform on a translate of a scalar subspace K_C. For restricted tests one can omit any unnecessary readings. For example T₀ alone suffices for all raw T₁ multipliers in rows 16,…,28 and openings 12,…,14. When using such a coarser leaf, choose prospective masks or omit the selection indicator only as justified for the specific fixed multipliers. The full C always suffices without a proposal-density cost.

On C the multipliers of the T₂ outputs in rows 0,…,14 are fixed. Call these outputs fixed-multiplier products, not fixed values. Row 15 has 28 big slots of openings, then 36 big slots of raw digits from T₁. Each of rows 16,…,28 has 64 big slots of raw digits. One raw big slot hides exactly 256 consecutive field readings: the eight radix-16 planes are turned into sixteen packed degree-128 cells at that slot. These readings are affine in setup on C. Write D_r for the linear part of all such readings in row r, with D_{r,J} denoting just slots J. If D_r vanishes the whole multiplier is known on C and can be moved to the fixed-multiplier list. A zero multiplier is a deterministic zero product. One may also remove an identical copy on the same band, recording how the retained product is reused. Only literal equalities of multipliers as functions on C are used here.

For each group separately choose a removal order for its remaining raw products. Choices below may depend on C, but not on unobserved raw readings. At a step targeting (r,b), the remaining set includes that product. Use a trial subspace L of K_C with these properties.

* It preserves every remaining raw source D_v, and the values of all fixed-multiplier products retained in this integration. It may also satisfy any stronger **fixed** linear restrictions on C.
* On band b the increments vanish outside a chosen subset J of the target's raw slots. On every other band still using the same target row require zero changes, unless those other products have already been removed.
* For each other remaining raw product on which L has nonzero setup support, include in a list A the field readings determining its variable multiplier entries on that support. One can simply take the whole relevant 256-word group at each supported raw slot. Put h equal to the number of these other products, including any with just fixed entries on that support, unless L already preserves them. Let D_A be the linear part of the concatenated list. A useful choice is to support L only on the target band plus bands with no remaining raw products. Then only same-band multipliers enter A.

Compute these ranks on C:

    d = rank D_{r,J} on K_C ∩ ker D_A,
    a_S = 1024 s |J| − rank π_S(L) + 128h.

Here S is a nonempty subset of the two degree-64 small signs, s=|S|, and π_S projects the increments at J in band b onto those small signs. This is ordinary scalar rank over F_q. One may decrease 128h to any valid uniform upper bound on the rank loss of π_S when keeping these h additional linear outputs at fixed A. For each S require

    32d ≥ 2048s + (8/s) a_S + 191.

Thus it is the **incremental rank against the exposed competitor slots**, not against every raw source on the leaf, which pays for the rank failure. To get the simple version of the test take J equal to the raw part of the whole target row. For example if the loss before the h products is ≤1024sm and h≤3, it suffices to have d≥256m+182, for m=0 through 24 or by the same formula generally. With d=8192 one can thus lose 31 effective big equations. An exact scalar projection may be much cheaper than counting every previous reading.

Finally on K_C require the remaining nonzero, distinct fixed-multiplier output maps to be jointly onto. This final check involves only C and the masks. It may instead be left as an arbitrary joint marginal of those outputs, without a rank condition, if their comparison will be handled separately. The latter is useful when the rank of the source or response is low. None of the tests asserts that arbitrary response rows are independent.

## Why this suffices

For the actual comparison at each step first hold the full linear raw readings of every remaining source. The multipliers of the remaining outputs are now fixed. On the true leaf preserve all other remaining products. If the target is not freely adjustable there, some nonzero functional λ of its 128 scalar outputs vanishes on the allowable increments. For the failure estimate it suffices to use L further restricted by the h other products. This restriction is determined by C and A alone. All other remaining products are preserved automatically.

On active sign set S the pullback of λ to the slots J consists of the packed target coordinates on the active signs multiplied in those fields by nonzero dual scalars, by the nondegenerate trace pairing. It must belong to the annihilator of the projected increment space, of dimension at most a_S. For s=2 undo the two pairings, CRT and the packing map to get a scalar space of dimension at most a_S in the logical raw digits. At most 16^a_S possibilities occur by coordinate pivots. For s=1 undo the one pairing and the invertible projected packing change in repeatfive.md. Logical projected pairs x±ιy have at most 256 choices and determine the two digits uniquely. Thus at most 256^a_S choices occur. In either case the entire selected D_{r,J} value is determined by the recovered digits.

Price this event on the earlier marginal at fixed C and A, **before** holding the other raw readings or the output values. The selected target field words have uniform law on an affine space of scalar dimension d. The number of possible λ on these signs is at most q^(64s). As d≤16384 and q^16384>2^(32·16384−1), the conditional failure probability is at most

    q^(64s−d) · 2^((8/s)a_S) < 2⁻¹⁹⁰.

This uses neither an independent digit law nor a conditional density for the other raw readings. The actual rank event can be evaluated once the source readings are known, before the output is integrated. On good leaves substitute the uniform target, discard its indicator and forget unnecessary source readings before the next step. Iteration gives independent uniform raw outputs in the group jointly with the retained fixed-multiplier readings. If their final rank condition holds, integrate them as well.

Removing all actual failures first costs less than 2⁻¹⁸¹ in total, since there are at most 140 targeted products and three sign sets. For each group discard the irrelevant indicators in the upper comparison on nonnegative tests. Extending up to 300 independent outputs to the full radix-16 grid costs less than 1.001. This is on the reached submeasure on which the base tests held, and does not estimate the probability of those tests themselves. A grouping chosen on C is valid for that conditional comparison. In subsequent numerical estimates its cost must be bounded uniformly or averaged at that earlier stage.

## Scope and reuse

This test is sufficient even for arbitrary repetitions if the ranks pass, and can exploit localized supports on any band. It leaves the last mixed row 29 separate. It also leaves the frequency of C failures unresolved. At an identified deterministic copy, an increasing energy estimate uses the *same* digit vector twice. In particular for an exponential of additive column costs the two local exponents add before taking the independent-grid expectation. One cannot apply the two independent single-occurrence prices without such a change. Any later theorem requiring independent digits within a tile still needs the actual grouping or an additional numerical comparison.
