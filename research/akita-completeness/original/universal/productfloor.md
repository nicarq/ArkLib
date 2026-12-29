# A rank-one obstruction to all eleven short-product bounds

**The hypothesis eliminated is the unweighted product estimate as a possible proof of unrestricted L3.** Each instance of (1) in [shortproduct](shortproduct.md) is false at one fixed input and zero query. Even the pointwise minimum of all eleven normalized prices, clipped at one, has fresh integral greater than **1.8 · 2⁻¹²⁸**. Thus changing how the 2⁻¹²⁸ budget is divided cannot rescue this particular estimate. The same obstruction applies to the stated prepoint test (1) in [shortendpoint](shortendpoint.md).

This is a written proof with exact arithmetic and layout checks. It is a lower bound on an upper estimate used by a proof. It gives **no lower bound on rejection, exhaustion or admission shortfall**. The [retained distribution](../reachability.md) still requires an estimate of the actual shortfall for every request and three later estimates.

## The quantity bounded below

Use the [original fresh proposals](outputlaw.md) through L2 with all three passing indicators S. Write Vⱼ for the [physical column energy](../TwoTailLaw.lean) with the binary allowance. Index the eleven rows of [the parameter table](shortproduct.py) by a. Let K, r, C₉, C₁₀ and b be that row. The realized price is

    Pₐ = 2⁻ᵇ E_A [1{|A|≤K} r^{∑ⱼ∈A(Vⱼ+4816σⱼ−Cₙⱼ)}].

Use the subset distribution, types and nonnegative structural flags of shortproduct, with zero flags on the direct row. The expectation in (1), multiplied by 2⁻ᵇ, is E[1_S Pₐ]. This follows by averaging the fresh L2 masks and endpoint at fixed earlier observations and tape. We first work on realized outputs.

Take J={6,9,30}. These are three distinct type-10 columns. In every row K≥3 and Pr[A=J]=1/(40³D) where D=(257/256)⁴³²(41/40)⁸⁰. On S retain only this term and drop the nonnegative flags. Then

    min(1,minₐ Pₐ) ≥ F(∑ⱼ∈J Vⱼ),
    F(s)=min(1,minₐ rₐ^(s−3C₁₀,ₐ)/(40³ D 2^bₐ)).

F is nondecreasing. The lower bound below holds also if any minimum or clipping operation is applied **after** a conditional expectation of these prices on the same data. The expectation of a pointwise minimum is at most the minimum of the expectations. The result does not cover a different price which first requires the actual rejection estimate to be large.

## Fixed request and event

Use q=2³²−99. The [layout checker](productlayout.py) uses the conventions of [the earlier construction](thirdfloor.md). Use native block 315 only. In a list of pairs (t,c) put s=(256t+c)/6. At coefficient packet 512·315+⌊s/5⌋ insert the following 2048-vector multiplied by 128^(s mod 5). Leave every other packet zero.

* Put 4v at (3,54), (7,218), (11,88), (15,204), (19,236), (23,46), (59,250) and both t=55,58 at each c=2,32,68,128. Here vᵢ is one if i mod 128<64 or i mod 4=0 and zero otherwise.
* Put the constant vector 32 at (15,6), (23,70), (3,198), (19,38), (3,102) and (55,230).

The 21 packets are distinct, fit the representative range and avoid local packet zero. Thus the zero query gives zero root opening. There is one nonzero native row, of rank one on each factor by the [short unit argument](thirdfloor.md). Every root proposal passes by 32·51≤112347 and every L1 proposal by 11·31·4≤1911. T₀ starts at X₁ row 79 column 9. On the constant slots the first root digit is zero and the second is −4, since each signed sum of root tap coefficients is odd. The root response digits outside the indicated supports in productlayout vanish.

Let I={2,3,10}. Require the same event on masks 55 and 58 as in [the three-column construction](thirdfloor.md#a-prefix-event-that-forces-six-low-cells). Namely put R=⋃ᵢ∈I[8i,8i+8), K′=R∖{16,80}. Inside [0,126) require common support on K′, equality of the four binary labels from the complementary pattern and of the parity on (16,80], and the signed sum with negacyclic wraps at 16 equal to two modulo four. Those conditions apply to each of the four repeated c values. At row 109 forbid translation of [0,256) by 16t modulo 2048 into any of the cells in I. This leaves 72 eligible taps below 126. No condition on row 79 is used.

Call the resulting event E. It depends on proposals, independently of the setup and fresh endpoint. Conditional on each root proposal, the matching count, Cauchy–Schwarz on five binary labels and the independent sign parity give

    Pr[E] ≥ binom(72,31) 2⁻³⁰⁰ ∑ⱼ₌₀²² binom(22,j) binom(104,31−j)²
          > .925 · 2⁻⁵².

By the same packed-pair argument, on E all coefficients of the indicated low X₂ cells from c=2,32,68,128 are 8 modulo 16. For i and i+512 the desired contributions come from 128 and 32. Columns 160,170,181,192 in X₁ overlap just the forbidden interval of the root suffix, so they do not contribute. The bit cells from B₁ have slice 1, which vanishes. This last fact uses i=2,3,10. For instance at i=0 and i=4 the slice need not vanish. The high cells from 10 and 138 might still contribute. As before, each needs at least 30 positive terms among 31. Their unrestricted signs at 79 and 109 cost at most 3·256·32/2³¹ conditional on E. Outside that deletion the two low cells give **28672 per column** at L2 passage.

## A lower mean for the middle cells

Use the bounded periodic energy Mⱼ of the two middle cells as in [middledeficit](middledeficit.md), on every fresh L2 proposal before making any deletions. At j=3i the two sources use k=341+i and k+512. For each side take the following L2 mask rows.

| Side | Rows carrying T₁ | Products | Extra rows | X₁ columns feeding those rows |
|---|---|---|---|---|
| k | 16,17,18,22,25 | 7,15,23,55,79 | 0,3,9 | 7,71,199 |
| k+512 | 15,16,17,22 | 3,11,19,59 | 1,4,10 | 39,103,231 |

Fix the root masks and the value of the one nontrivial T₀, which is uniform because one short native multiplier is a unit. Allow q⁻²⁰⁴⁸ for T₀=0. The nine T₁ readings are jointly uniform for any other T₀. To see this, use U[h] for a setup slot of 2048 words. First use U[9…19] against the digits of T₀ to adjust T₁[79]. A nonzero digit vector in a slot is a unit. These slots may affect other readings. Next use the following separate pivots to adjust the rest.

    t      7   15  23  55   3  11   19   59
    h    218  204  46  32  54  88  236  250

They are outside the native reads, and none touches row 79 or another target. Each corresponding X₁ low multiplier is nonzero. All these rows depend only on the fixed root proposal and T₀. In particular this comparison does **not** condition on all of X₁, since earlier compression also reads U[9…19]. The event E does not affect the comparison. The marginal law of the selected packed planes on a side is dominated by (2³²/q)^(128n) times the independent grid for n=5 or 4.

At each of the six extra entries the sole input in X₁ is constant −4. The odd L1 tap count forces each low digit to be ±4. Thus after packing, the absolute histogram of the cell has exactly 48 zeros, 32 fours and 48 eights. This conclusion needs no independence of these cells.

For clarity, let A_d be the folded absolute Fourier coefficients of the centered periodic middle square, at frequencies d=0,…,64 as in middledeficit. Average L2 signs first. For each chosen row the remaining product of absolute cosines at frequency d uses its 31 original support positions. Drop every other factor by magnitude one. For each extra row the available majorants on 128 taps have values 1, |cos(πd/32)| and |cos(πd/16)| with the stated histogram. For a uniform plane use 32 copies of N([d]) and 96 of N([d,d]) from the fourth-norm calculation of middledeficit. There are at most two occurrences of any raw digit in this one-frequency calculation. Hölder with exponent four remains valid. The uniform-plane estimate uses the joint grid only after the extra-row bound has been made uniform over all possible arrangements.

For either list with sum T, minimum L and maximum H, define

    C = ∑_{(n,k,m) cylinders} m·2⁻⁹⁸ H^(31−k) min(H,(T−(128−n)L)/n)^k.

The [colex cylinders](middledeficit.md) fix 31−k taps and sample k without replacement out of n. The mean elementary product is at most the k-th power of the mean by Maclaurin. Use Cₑ for the extra list and Cᵤ for the uniform list. This bounds the relevant average after the independent support draws even when arrangements or other rows share setup data.

[productfloor.py](productfloor.py) bounds (2³²/q)^(128n) ∑ A_d Cₑ(d)³ Cᵤ(d)ⁿ by 2.29 for n=5 and 3.20 for n=4, using integer enclosures of the trigonometric values. Each cell has weight 224 in the packing identity. This gives

    E[Mⱼ | E] ≥ (1−q⁻²⁰⁴⁸) 224 (43−2.29−3.20) > 8400.

## The opening and image terms

On E, X₂ rows 0,1,3 are empty at column zero and have all 128 entries nonzero at columns 98,514,194 respectively. These are the rows whose opening digits enter J. For each word of [Stock.openingTrace](../StockSource.lean) use the 40 base-field coordinates in the ten active endpoint variables. The resulting polynomial is multiaffine of total degree at most ten. Restricting to Boolean scalars selects the given column by the equality weights. The values at column zero and the indicated nonzero column differ, so there is a coordinate with nonzero derivative polynomial of degree at most nine. Except with probability at most 9/q over the other coordinates this word is uniform on varying the remaining coordinate. The endpoint is still fresh even after L2 passage. Every radix-16 letter has at least 2²⁸−99 preimages per plane. By the packing identity, each conditional opening energy has mean at least

    224 (1−9/q) (2²⁸−99) · 344/q > 4815.

The individual means suffice. No joint distribution of the three opening energies is assumed.

The 15 T₂ products have the [earlier triangular order](thirdfloor.md#fifteen-independent-images-after-observing-x₂), with two changes. At row 3 use c=68, which has the two contributing X₁ rows 55 and 58. Event E gives the required nonzero multiplier within the block. At row 29 use u=42 instead of 40, hence bit 30 of the first B₁ slice. The complete pivot table for slots U[64b+u] is

| Row | Bands b | u | Source of a nonzero multiplier |
|---:|---|---:|---|
| 16 | 2,3,5 | 20 | T₁[7] |
| 22 | 6,7,9 | 20 | T₁[55] |
| 3 | 4,5,7 | 12 | paired low at 68 |
| 9 | 8,9 | 36 | single low at 204 |
| 10 | 1 | 14 | single low at 218 |
| 29 | 0,1,3 | 42 | bit 30 of B₁ slice 0 |

The 15 slots avoid all reads needed to fix X₂. The checker includes all native slots, the root outer slots and compression, every possibly active X₁ column, both L1 outer matrices and the two compressions. At c=204 and 218 every index divisible by four sees 31 terms of magnitude four before taking the low digit. These guarantee a nonzero cell in each block. For rows 16 and 22 require the first 256 words of each indicated T₁ to be nonzero as a vector. The same requirement at T₁[15] gives a unit against U[120] in B₁ slice 0. This slot is outside the root and T₁ reads. Averaging over it before imposing any subsequent restrictions makes the reduced slice uniform. Bit 30 vanishes everywhere with probability at most (2³¹/q)²⁵⁶ on that event.

Let G require these nonvanishing tests, the high-cell deletion to have succeeded and the fresh L2 proposal to pass. The losses conditional on E are at most

    3q⁻²⁵⁶ + (2³¹/q)²⁵⁶ + 3·256·32/2³¹ + .00472 < .005.

The last charge is from [Stock.early_score](../EarlyStock.lean) before examining the fresh masks. The three T₁ marginals for this display have unconditional uniformity given E, even if T₀=0, by their separate pivots. Since 0≤Mⱼ≤28672, we get E[Mⱼ | E,G]≥8280. Indeed the lower bound (8400−28672s)/(1−s) is decreasing for 0≤s≤.005.

Expose everything except the 15 slots. This fixes E,G,X₂, the selected L2 proposal and the opening, as well as the contributions

    Y = ∑ⱼ∈J (28672 + Mⱼ + Oⱼ).

Here Oⱼ is actual opening energy. Thus 0≤Y≤215040 and E[Y | E,G]≥3·(28672+8280+4815)≥125280. The latter is an average over fibers. In the prepoint test one can replace each Oⱼ by its center. Every nondeterministic route in that table uses at least 6000. A bound valid at all endpoints is at least the expectation just proved. It is therefore enough to use 4815 on each prepoint column.

The layout check verifies that later pivots in each band have zero coefficient in every earlier target. One ordinary short unit in each of the 15 blocks suffices for surjectivity. The joint image on every such fiber is uniform on 15 independent 128-word products. The three tiles are distinct, so the 1920 selected letters dominate the uniform digit grid with density at least ((2²⁸−99)/2²⁸)¹⁹²⁰>.999. Write T for their total packed energy. The omitted high cells are nonnegative, hence ∑ⱼ∈J Vⱼ≥Y+T.

## Exact lower bound after clipping

For integer y in [0,215040] the grid satisfies

    E_grid F(y+T) ≥ 2⁻⁷⁵ (1 + (y−125280)/600).

Here the law of T has numerator polynomial A⁴⁸⁰ B¹⁴⁴⁰ and denominator 16¹⁹²⁰ with A(t)=∑ₐ₌₋₈⁷ t^(a²), B(t)=A(t²). Use [productfloor.py](productfloor.py) to reproduce this finite inequality. Its recurrence for H=A⁴⁸⁰ B¹⁴⁴⁰ uses H₀=1 and AB H′=(480A′B+1440AB′)H. It keeps bins of width 32 on [65024,86016), at their lower endpoints. All other terms may be dropped. The power bounds round down using scale 2¹⁹⁰. The right side is nonpositive through 124680. Check each subsequent interval of width 32 with F at its left edge and the affine function at the right. The last interval uses 129800 and 215040 as its two edges. The smallest certified ratio of the lower to upper quantities exceeds 1.0845. No floating point comparison is used.

By nonnegativity one may use the .999 grid factor before using the affine bound. Averaging on E,G gives

    E[1_S min(1,minₐ Pₐ)] ≥ Pr[E] · .995 · .999 · 2⁻⁷⁵ > 1.8 · 2⁻¹²⁸.

This also lower bounds the expectation under first-passing selection, since the first proposals of the tables alone realize the fresh submeasure. The bound survives deleting 2⁻¹³⁶ of the mass, because the test is clipped at one. It rules out the original tests even without asking for a separate L3 allowance. It does not apply to a smaller upper bound obtained by using the actual total rejection price before the product comparison.

## Four distinct draws do not fix the obstruction

This same request rules out (1) of [FourDraw](fourdraw.md). Write
Q = min(1, ∑_c Z_c / .17). For any one of the three type-10 columns, let
v be its energy and d(v) its direct12 price rounded as in FourDraw, in units
of 10⁻⁹ and capped at 512. Put

    g(v) = min(1, 4·(2/65)·(59/65)³·.41¹⁰²·max(.41,d(v)/1.92)³⁴ / .17).

Then Q ≥ g(v). Indeed place this column in any of the four positions of
its class. The four events are disjoint on distinct tuples. Draw the three
remaining indices in order, avoiding the fixed index and all earlier draws.
Each draw retains weight at least 1−3·(2/65). The other three scores are
at least .41 each before exponentiation. This argument works under any
regrouping that preserves the weights of the two types.

For this column let y = 28672 + Mⱼ + Oⱼ and let T₅ be its five image
energies summed. Then y ≤ 71680 and E[y | E,G] ≥ 41767. On each fiber
the same .999 domination applies to its 640 letters. For 0 ≤ y ≤ 71680,

    E_grid g(y+T₅) ≥ 2⁻⁷⁵ (1 + (y−41760)/260).

The checker uses A¹⁶⁰ B⁴⁸⁰, bins [20512,30720) of width 32 and rounds
the scores down. It verifies monotonicity and saturation of direct12.
The y intervals start at 41500 with 160 steps of 32 and a final interval
through 71680. The minimum ratio exceeds 1.4947. Thus even E[1_S Q] is
greater than 1.8 · 2⁻¹²⁸.

One can allow a choice between FourDraw and all eleven realized product
prices *after* seeing the output. At least one of the three columns has
energy at least ⌈s/3⌉, where s is their total. So the minimum is at least
F₊(s) = min(F(s), g(⌈s/3⌉)). For the original 1920 letters the same checker
gives

    E_grid F₊(y+T) ≥ 2⁻⁸¹ (1 + (y−125280)/750).

The y intervals begin at 124530. The minimum ratio exceeds 1.7010.
Averaging gives a lower bound greater than 1.8 · 2⁻¹³⁴ = 7.2 · 2⁻¹³⁶.
This exceeds both .992 · 2⁻¹³⁶ and the revised 2.5792 · 2⁻¹³⁶ allowance.
This last comparison concerns realized prices on the same output. It does
not combine prepoint estimates and realized prices taken on different data.

In the [physical replay](../diagnostics/physical.md) of block 315 the three
large columns coexist with zero actual shortfall. A replacement estimate
must account for the contribution from the rest of the columns before
charging these three columns for rejection.

## Lean scope

[ProductFloorLaw.lean](../ProductFloorLaw.lean) fixes the 21 packets, zero
query and 15 re-randomized slots. The private theorem `first_cost` proves
that the mean after redrawing those slots equals `Stock.firstThree` of
the original cost. It uses the actual first three trials and endpoint.
There is no rank condition in the measure identity.

The theorem `from_fibers` is conditional. Its M and O are per-column means
over either one or the three selected columns. Subtracting 28672 from
41760 gives 13088. For the short product, FourDraw and their realized
minimum use (s,d) = (200,2⁷⁵), (260,2⁷⁵) and (250,2⁸¹), respectively.
The grid slope in the three-column cases has been divided by three.
The theorem charges the discarded part of the middle energy, integrates
the affine bound and proves a common lower factor .919. The last two
arithmetic lemmas give the stated budget comparisons.

The mask event probability, survival estimate, digit and opening means,
price comparisons and grid bounds above are written arguments with finite
checks. They have **not** been instantiated as Lean premises. The theorem
does not discharge any of the four fields of [Retained.Estimates](../RetainedBudget.lean).

## The capped joint estimate fails as well

The same request violates (1) in [coupledclip](coupledclip.md) by more than
2⁷⁰, even on the permitted submeasure. This removes the proposed estimate
of the 174 remaining products as a route to unrestricted L3. It uses just
one option and the marginal means of nine image planes. The comparison
for the other 126 products is unnecessary here.

Take the first group of [splitmoment](splitmoment.md), tiles [0,8). Its
64 columns all have type 10. The unnormalized weight on **exactly**
J={6,9,30} is w = 2⁻¹⁶⁰ · 5⁶¹/6⁶⁴. In each column, two of the five
image planes are in [the set of 126](prefixweighted.md). The following
indices solve (3312+8i+j mod 8) mod 512 = j, where only j is reduced
modulo eight in the inner expression.

| j | In the 126 | Other images |
|---:|---|---|
| 6 | 162,226 | 34,98,290 |
| 9 | 163,227 | 35,99,291 |
| 30 | 165,229 | 37,101,293 |

Let Jⱼ denote the sum of the three other plane energies. With r=1.002,
the center in the combined factor B O J of that option is
21000+6210+3·5490 = 43680 per column. At a prefix x, the factor averages

    1{L2 pass} r^(∑ⱼ (Zⱼ + Oⱼ + Jⱼ − 43680))

over **one** fresh mask tuple and **one** fresh endpoint. Here the prefix
has passed L0 and L1. The factorization uses independence of these two
draws given x. Neither independence of the columns nor a fresh setup is
available or needed.

On E,G drop the nonnegative high cells and put

    U = ∑ⱼ∈J (28672 + Mⱼ + Oⱼ + Jⱼ − 43680).

The 15-slot redraw preserves E,G. Each of the nine unpaid planes thus has
conditional mean at least 224·(2²⁸−99)·344/q > 4815. Combining this with
the earlier middle and opening estimates gives

    E[U | E,G] ≥ 3·(28672 + 8280 + 4·4815 − 43680) = 37596,
    U ≤ 3·(2·28672 + 4·14336 − 43680) = 213024.

The upper bound U ≤ 36000 + 177024·1{U≥36000} gives

    Pr[G and U≥36000 | E] ≥ .995·1596/177024 > .0089.

Let t(x) be the conditional probability of E,G,U≥36000 over the two draws.
E depends only on the prefix and guarantees the first two passes. Thus
t(x) vanishes off E. On these draws the actual response energy includes
the two low cells and both middle cells. Consequently B O J ≥ r³⁶⁰⁰⁰ t(x).
Exactly, r⁵⁰ ≥ 1.105, 1.105¹⁰ ≥ 2.71, 2.71⁷² ≥ 2¹⁰³ and
2⁻²¹ w · 2²⁰⁶ ≥ 1.

With prefix density d in [0,1] the capped sum therefore dominates
d(x)t(x)². Apply t² ≥ 2·.0089 t − .0089² **on E** and charge at most
1−d there. The allowed deletion on passing prefixes is at most
2⁻¹⁴⁹⁰ + 2⁻¹⁴⁷ < 2⁻¹⁰⁰. Hence the left side of (1) is at least

    .925 · 2⁻⁵² · .0089² − 2⁻¹⁰⁰ > 2⁻⁶⁶.

The proposed upper bound is .739 · 2⁻¹³⁶. This contradiction uses the
specified weights, exponent and centers. It leaves the abstract inequality
in [SplitMomentLaw.lean](../SplitMomentLaw.lean) intact. In particular it
does not apply to a test that first checks the sum of rejection prices
over the whole output.

Run [the exact arithmetic](productfloor.py) for the image positions,
weights, growth and mass bound. The code only needs the nine individual
plane means here.

The private theorem `CoupledFloor.obstruction` in
[CoupledFloorLaw.lean](../CoupledFloorLaw.lean) proves this lower bound
for the actual expression `SplitMoment.caps T (SplitMoment.pair2 T)`.
It derives the tail inequality, the factor 2¹⁰³, the conditioning and
the comparison with the clipped sum. It assumes the event and energy
bounds, a term with at least the stated weight, and the pointwise
factor bound on that event. The identification of that term and the
energy means above remains a written instantiation. This result rules
out the proposed premise `unpaid` of `SplitMoment.third_of_coupled` for
those specific prices. No field of the retained proof follows from it.
