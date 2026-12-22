# Eight rows in a response block

Keep the original request law of [the shared experiment](../../historymass/README.md#experiment), the same setup, all rejection tests, labels, retries and the direct 73,231-byte schedule. Fix the input and ordinary query before the draws. On a raw early proposal fix the setup-independent data through a passing L0 draw as in [rows.md](../centered/rows.md). Use local L1 passage only in defining a hit. This proof needs no distributional assertion conditional on passage.

For each block in 0–5, 10, 11 satisfying the condition below one may select **eight** physical rows from the input alone. For every selected row and fixed nonzero output character χ, the absolute value of $\mathbb E[Iχ(T_2)]$ is at most

| Components of χ | k | Bound |
| --- | --- | --- |
| both | 1 | 2⁻⁹⁷ |
| one | 2 | 913/10⁷ |

I denotes local passage with nonzero packed source for the block. These are marginal bounds, with no independence between images.

It suffices that at least one active product supplies a low digit in the block, that at most two active products touch it, or that at most two of the intersections L ∩ Zₐ below are nonzero. Blocks 0 and 3 always satisfy this condition. The final section deals with the other six together.

## Local spaces and the row dimension test

Use the exact native-word group observations of [rows.md](../centered/rows.md). An active piece is from a nonzero row of the root matrix M. The field order is q = 2³²−99. The first eight groups of 256 native words in T0[i] are encoded by eleven balanced base-eight layers per group, cut into eleven S1 slots of eight layers each. The T0 products are linear in the uniform tape. Observations from one piece span a space of dimension 256g, g = ceil(8n/11) where n counts touched slots. With L the joint dual span, put L⁺ = L + SL for the simultaneous big negacyclic shift S by 64 and D⁺ = dim L⁺. The shifted observations from one piece cost at most

    d = 256g + 64·1[g<8].

Distinct output rows a of the same block use disjoint big addresses. Thus the ten localized intersections L⁺ ∩ Zₐ have total dimension at most D⁺. As in the cited proof translation on the affine observation fiber cancels the character unless its pullback lies in L ∩ Zₐ. A hit means this inclusion and I. At hits the logical digit vector after projection π belongs to a *fixed* linear space W with p = k dim W. For k=1 use the identity. For k=2 project each 128 coefficients onto pairs x + σx′ at distance 64 with σ² = −1, using the active small component. Here one uses the disjointness of the paired space and its shift by 64, followed by the invertible recovery of projected logical digits in the cited proof.

Recompose complete positions (all three planes present) by coefficients 1, 16, 256 after projection, calling the map R. Let V = R(W), e = k dim V and r = p−e. For S1 row s write Jₛ for the set of complete positions it receives from active pieces and Vₛ for the part of V supported on Jₛ. Write vₛ = k dim Vₛ. Each of the 44 rows meeting these T0 products contains only T0-derived slots across the window. Changing just its mask between hits produces a difference in Vₛ. Thus vₛ ≤ e.

Suppose Hₛ actual digit coordinates on Jₛ can be taken from a jointly uniform list of native words within row s. The row test is successful as soon as

    Hₛ > vₛ + 120.

To see this, use the companion choices in [rows.md](../centered/rows.md). With a companion when k=1, or the required two separate companions when k=2, the vector of original S1 slots on Jₛ lies in a fixed linear image of Vₛ or Vₛ × Vₛ of dimension at most vₛ. The maps use only the specified masks and input. In the first case invert the unit mask difference. In the second case differences on paired classes t,t+4 modulo eight give π(y) and π(X⁶⁴y) after undoing their within-class changes. These determine y by the antiperiodic boundary. Restrict the linear image to the Hₛ coordinates.

Enlarge the jointly uniform centered words to independent full centered 32-bit words at density less than 2. The total number used is ≤190464. In exposure order the lower ten balanced digits are uniform on eight choices and then the top on four choices given the lower ones. For codimension h in selected coordinates, reverse elimination of the h equations makes each of h pivot digits a function of earlier digits. Thus membership probability is at most 2·4⁻ʰ. This is the digit pivot count of [repair.md](../strips/repair.md) with unrestricted earlier digits. In particular we count actual digit coordinates in this argument, without a factor for having observed extraneous layers.

The same companion union bounds now cost at most

    2⁻¹²⁹ + 2¹³⁰ · 4⁻¹²⁰
    118453795965701925162118850689 / 1298074214633706907132624082305024
        + 8·3³² · 4⁻¹²⁰

respectively. The first term of each line counts the missing companions as in [classcount.py](../centered/classcount.py) and rows.md. Each sum lies below the claimed bound.

## The two widths

For each target row use w = dim(L ∩ Zₐ) and v = dim(L⁺ ∩ Zₐ). Put D = dim L and U = dim L⁺. Thus w ≤ v, Σ w ≤ D and Σ v ≤ U. In a single character test use the projected space W. Put p = k dim W. Then p ≤ w when k=1 and p ≤ v when k=2. Let V be its recomposition on complete positions and set e = k dim V and r = p−e. A successful comparison always means the same upper bound as above on the absolute first moment of I times this character.

Suppose an active complete slot exists. We prove success under **any** of the following upper limits on p. Use t=250 when 169000 ≤ U ≤ 174599 and zero otherwise.

| k | Limit |
| --- | --- |
| 1 | floor(D/3) |
| 1 | floor(U/3) − t |
| 2 | floor(U/3) + 2t |

For each row failing some test, either D < 3w and U < 3(v+t), or U+6t < 3v. Three such failures contradict the width sums. Indeed if all three use the first alternative, add the three D bounds. Otherwise add their U bounds. This is [JointProjection.mixed](../pool/modules/JointProjection.lean). Thus at least eight rows work for all characters. This argument needs separate bounds for the two kinds of characters on the same output, without choosing the row according to the tested character.

## Sharper compatibility

Let Jₛ be the active complete positions in S1 row s. For B ⊆ Jₛ take Hₛ(B) jointly uniform digit coordinates on B in the sense of the row test there, and put hₛ(B) = max(0,Hₛ(B)−120). For each subset take the best order of revealing its contributing whole products. At rank increment two take every layer on B, at zero take none, and at one take the largest number of those layers in any cyclic run of four native groups. Each counted layer contributes 256 scalar coordinates. For one factor the four successive groups are uniform by big negacyclic translation, including across a wrap. The two ends of a product or a set missing its interior are treated by this same direct count.

If the row test does not already give success then e ≥ 1928 and, for all s,t,

    hₛ(Jₛ) + hₜ(Jₜ ∖ Jₛ) ≤ e.

In fact Vₛ and Vₜ are subspaces of V. Projection forgetting Jₛ kills Vₛ, so its rank on Vₜ is at most dim V − dim Vₛ by [JointProjection.compatible](../pool/modules/JointProjection.lean). The inverse companion maps above act separately on each position. Thus the row test on t is valid also on the surviving coordinates using this projected dimension. For the lower bound 1928 take one complete active slot from its marginally uniform product and subtract 120.

## Qualifying intervals

Use the 21 complete positions in layouts 0 and 2. In layout 1 use the 20 complete positions and the next low position. The extra position is excluded from V and the preceding row tests. The detector only reads low digits there. All three layouts therefore have 21 possible low positions for this test. Reflection of layout 2 reverses position and slot order relative to layout 0. The layer windows, cyclic runs and costs are invariant under simultaneous reversal. The detector below only uses the total count and distances between positions, without changing the actual layers.

Allow intervals to cross product boundaries. For each row enumerate the active sublists of its at most three pieces. For two active pieces allow combined ranks 2, 3 or 4. For three write the pair ranks as 2+pᵢ and the total as 2+u. By monotonicity and submodularity, max pᵢ ≤ u ≤ min(Σpᵢ−max pᵢ, 2+min pᵢ). This enumeration may include unrealizable rank functions. There are 44 S1 rows. Their types contain the actual position-to-product slot maps and widths. Each of eleven types occurs four times. Use a separate calculation for D with the unshifted widths 256g and U with the shifted widths 256g+64·1[g<8]. For a length L, choose any nonnegative weights z on its 22−L starts. A qualifying interval must be fully covered by exposed active pieces. It may require one or two ranks of each piece according as all its touched groups fit in four consecutive groups or need more. The check uses the interval between the extreme group numbers, so it can only undercount crossings of the cyclic boundary. All the selected native words on one qualifying interval are jointly uniform across qualifying rows.

For clarity, the precise calculation of the bound on D or U if no interval qualifies in M rows is as follows. The local rank d(A) of whole products A is over the two big factors together. Let aᵢ denote individual observation widths. For an ordered early list E of active products in one actual row use

    C(E) = min over active supersets T of E of
           1024(d(T)−d(E)) + Σ_{i active outside T} aᵢ.

Expose the chosen early lists row by row as whole products. Each actual rank increment hᵢ is between zero and its local list increment by submodularity. Rank of the remaining observations is bounded by the sum of C(E), since the earlier whole products are known even on adding all later rows. Count the rebate zⱼ on each start qualifying in this row according to h. A row contributes at most

    Q = min_E max_h [ C(E) + 1024Σ hᵢ − Σ_{qualified j} zⱼ ].

The lists can be fixed from the input and z before any draw. Shapes with larger rebates and no larger cost can be omitted in the inner maximum. If there is no qualifying interval in M rows, all rebates together are at most (M−1)Σz. With the empty early list and no rebate the same calculation gives the unconditional local rank bound. Here M is 12 for k=1 and 8 for k=2.

Take in each type an actual representative with largest Q. Its compatibility with every other representative follows from the row tests, independently of the early lists. Maximize the sum of eleven values over all pairwise compatible representatives. Four times the maximum plus the total rebate allowance bounds D or U under the supposition. The search keeps options in decreasing cost order. It can omit an option when a remaining one has at least as much cost, contains its set of active positions and has no larger h on deleting any possible set of positions of another row. These conditions preserve both orientations of the compatibility inequality. In branch and bound the sum of the largest remaining costs is an upper bound. The empty profile is always compatible. The two JSON files give only candidate weights. Their optimality is irrelevant.

## The integer proof

The file [rowwidths.py](rowwidths.py) checks the physical layouts from actual T0 indices, both width totals and compatibility. For each e test each of the three limits in the table. The test for D is independent of U. For the two U limits divide into the three integer ranges for t, including both endpoints as indicated above. Each test has an unknown size d, equal to D or U, in an inclusive interval [lo, hi]. It assumes p ≤ floor(d/3)+a, where a is the adjustment in that test. The current upper endpoint needing proof is the lesser of hi and the unconditional rank bound. Sizes up to

    max(lo−1, 3(e−a)−1)

need no proof since e ≤ p. At each length L check whether the rank bound under nonqualification is at most the already covered endpoint for some supplied z. If so, beyond that endpoint the detector applies up to d = 3(e+rₘₐₓ+1−a)−1 inclusive. The residual limits rₘₐₓ are the first entries in [rowlimits.py](rowlimits.py), verified by [rowbounds.py](rowbounds.py) using the [low-digit test](detector.md). This covers the entire required range on every test. All changes of profile eligibility or compatibility occur at the single and pair thresholds generated in the script. The empty set among the ignored sets includes the single thresholds. Between two thresholds the rank bounds stay fixed and the smallest possible e is the harder test.

## No complete active slot

If there is no complete active slot, at most eight active edge products each contribute 320 to U, by the physical count in rowwidths.py. Therefore U ≤ 2560. Select eight rows with v ≤ 853. If an active low position exists, use the one-slot companion count of [rows.md](../centered/rows.md), counting differences of patterns. At fixed character, low differences between two hits belong after projection to the low image of W. There are at most 31ᵛ possible differences, since the raw alphabet is −15,…,15 and k=2 pairs inject by shortness. Indeed the difference of two pairs giving the same projection has coordinate magnitudes at most 30 and sum of squares zero modulo q. For distinct supports, the low difference alone modulo 16 recovers the original S1 slot by the cited ring argument. Thus the bound is

    2⁻⁹⁸ + 2¹³⁰ 31⁸⁵³ / 2⁵⁸⁸⁸ < 2⁻⁹⁷.

Otherwise only the last-slot pieces on the unreadable edge can contribute. By the degree bound at the end of [rows.md](../centered/rows.md) the number of nonzero intersections is at most the number of active products. Under either remaining condition at least eight rows have w=0, hence no hits.

## Combining the eight blocks

Retain all [198 assignments](../bridge/README.md#what-to-measure), including six in each response block. Add two more in block 0 and two more in block 3. For each of (1,2), (4,5), (10,11), add two more in a single qualifying member. Break ties by the lower block and then the lower physical rows. Even if all six earlier assignments are among the eight new comparisons, at least two comparisons remain available. The designation uses only the root.

To see why a member qualifies, suppose the second block b fails. It must have an active product, and every active piece there supplies only its last slot on the edge missing the low digit. Such a product has

    (16768 + 11i + 10) mod 256 = floor(64b/3).

Its preceding ten slots are complete in block b−1. Thus the first block qualifies. The script checks these slots on every such product in each pair. This gives 208 assignments, with no independence hypothesis across them.
