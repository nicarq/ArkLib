# Six rows on each of eight response blocks

Use the fixed admissible root and ordinary query, original unselected L0 and L1 proposals and paged ideal setup U. The source paths in this note are relative to the Akita completeness research directory. The preliminary choices are the same ones as in foldlaw/argument.md. In particular fix passing L0 coins and other setup-independent data. The only L1 stop used locally is passage of every contributing response scalar in the block. No conclusion here depends on conditioning the L1 masks on a pass.

For each of blocks 0–5, 10 and 11 there are at least six rows chosen from the root alone with the following property. Let I indicate local passage with nonzero packed source for that block. For a fixed nonzero additive character χ of **one** of these actual T2 outputs,

    |E[I χ(T2)]| ≤ 2^(-97)              if both small components are active
    |E[I χ(T2)]| ≤ 913/10^7             if just one component is active.

This is a separate marginal estimate for each fixed character. The proof actually bounds the probability of I and the failure of that character to cancel on a setup fiber. It does not claim simultaneous uniformity. On a zero source the entire output is zero. Always discard unrelated restrictions from a nonnegative test before using these bounds.

## Physical rows

Use F of order q = 2^32−99 and R_n = F[X]/(X^n+1) for n = 2048 or 128. We use the factorization into the two field components X^(n/2) = ±i of frequency/argument.md, i² = −1. A nonzero polynomial of coefficient magnitudes at most 64 is a unit. A zero component would imply that the sum of the squares of each pair of coefficients was zero modulo q, hence zero over the integers. This applies to active root entries, source entries and nonzero mask differences.

The first 16,768 big slots of S1 are fixed by the L0 data including the corrected six radix-eight response slots. Each product T0[i] = M[i]U then supplies eleven slots, from 16768+11i up to 16778+11i. In each product divide the words into eight groups of 256, take eleven successive balanced radix-eight digit layers per group, concatenate and cut every eight layers into a slot. The suffix starts at 28,032. These statements use the order in moving/history.hpp and law/prefix.hpp with the corrected radix of reference/model.py.

Write S1[r,j] for slot 256r+j. At position j the response is the integer negacyclic sum of m_r(X^16) S1[r,j] over r = 0,…,109. Mask m_r is uniform over 2^129 words formed from the first 2^98 colex supports of cardinality 31 with independent signs. The 110 masks are independent. The coefficient bound 110·31·4 < q/2 precludes wrapping. Each position gives three radix-sixteen digit planes numbered 3j, 3j+1, 3j+2. A plane splits into sixteen small entries of length 128 with the given invertible packing. Each target block uses the 64 planes starting at 64b. These meet 22 positions and avoid the nonlinear suffix. Every product touching the window contributes in one S1 row only. Each S1 row contributing products has only such slots throughout the window and contains at most three pieces. There are 44 such rows. For one piece use

* n for the number of slots touched,
* e for the number whose low plane is present,
* f for the number with all three planes present.

Both the n slots and the f complete slots form prefixes or suffixes of the eleven. Each touches g(l) = ceil(8l/11) groups for l = n or f. All assertions of layout are tested in geometry.py and the reverse layout in controls.py. A piece is active when M[i] is nonzero. An inactive product supplies zeros.

## Observations and dual spaces

Observe exactly the g(n) complete native groups per active piece, including words for which only some layers are used. These linear measurements z have dual span L with F-dimension D. Let S shift each big dual slot by 64 with negacyclic wrap. Put L⁺ = L+SL, D⁺ = dim L⁺. Each partial product observation is a contiguous interval of scalar positions, hence

    D⁺ ≤ D + 64 · number of active pieces with g(n) < 8.

This uses rotation of multiplication and the ordering of the dual coefficients, as in foldlaw/argument.md. The tape conditional on z is uniform on one affine fiber and the masks with z fix the source. The ten output rows use disjoint bands of 64 big setup entries each, split into consecutive small entries. Write Z_a for the dual vectors supported on row a. The ten L⁺ ∩ Z_a have direct sum inside L⁺. With w = floor(D⁺/5), at most four have dimension greater than w. Select any six of the others by a fixed order, with one edge case below.

For the chosen row, test the character on this setup fiber. It cancels by translation unless its pullback belongs to P = L ∩ Z_a. A hit means this inclusion and I. When both small components are active, invert the character multiplier on each entry and undo packing. All hits have the logical source in a fixed linear space of dimension ≤ w.

When only one component is active, the pullback lies in the paired subspace of the corresponding sign. The intersection there with P has dimension ≤ w/2. Indeed that intersection and its 64-shift are both in L⁺ ∩ Z_a and have zero intersection by frequency/argument.md, section on loss of output rank. The consecutive length-64 chunks would have to satisfy a common ratio ±i around an antiperiodic circuit of length 32. The ratio raised to 32 is one. Invert the active component multiplier. Undoing packing on the component gives the projection π that takes each consecutive 128 logical digits to the first 64 plus σ times the last 64 for one fixed σ² = −1. This is the invertible change of projection coordinates from frequency/argument.md. In the notation of its packing formula, p_j+σp_(4−j) = 2(a_j+σ b_(4−j)). The identity on basis vectors is also checked in controls.py. The projected source at a hit therefore belongs to a fixed linear space of dimension ≤ w/2.

Let k = 1 in the first case, 2 in the second. Use π for the identity in the first case. Recompose each full triplet by adding its logical planes with coefficients 1, 16, 256 and project by π, which commutes with recomposition. The resulting values at hits lie in a space V of dimension ≤ w/k. For a chosen S1 row r let J_r be the set of complete positions supplied there by active pieces. Let V_r consist of the vectors in V supported on J_r, and put v_r = k dim V_r. Differences between two hits varying just mask r belong to V_r. In counting, take the hit value less the value at one reference hit on the same setup with the same frozen masks, or zero when there are no hits. This translation puts the values in V_r without changing any differences.

## Reading a short row from separate mask changes

Let x be the vector of original S1[r,j] for j in J_r. Its scalar grid is [−4,3]. Suppose every atom of x has setup probability ≤ 2^(1−H), before observing z. A bound on any projection of x also suffices. Freeze all masks except r. Differences at hits have the form

    π((m−m′)(X^16) x).

A hit with no companion for k = 1 costs at most 2^(−129). Otherwise a fixed pair of masks gives x by inverting a unit. Its possible values lie on the grid inside the image of V_r under this inverse, at most 8^v_r values by a pivot projection. The count using all ordered pairs, divided by 2^129, gives a further probability at most 2^(129+3v_r+1−H). The checked lemma PooledCost.MaskDifference.two_hits includes the fiber count and uses PooledCost.SliceGrid.section_bound.

For k = 2 divide the 128 potential mask coordinates into eight residue classes mod 8. A change in class t has multiplier X^(16t) A(X^128). A nonzero change gives a unit. The A part commutes with π in the sense that it applies the same negacyclic convolution on the sixteen consecutive chunks after projection. Each change in a single class can therefore be undone up to the initial shift *before* the projection. Two separate changes in t and t+4, for 0 ≤ t < 4, recover π(y) and π(X^64 y) with y = X^(16t)x. The combined map is invertible by the same antiperiodic argument. In detail, zero under both projections forces consecutive 64-chunks of y to have ratio −1/σ, and the boundary relation has an extra minus. Thus x lies in a linear image of V_r × V_r and has at most 8^v_r grid values. Each inverse here is fixed by the mask choices and the tested character, independently of setup.

For a vector of eight class sizes n_t summing to 31 put u_t = binom(16,n_t)2^n_t. Choose t minimizing 1/u_t + 1/u_(t+4). For fixed other classes there are u_t u_(t+4) potential masks in the two classes. Mark the disallowed colex masks as nonhits. At most u_t + u_(t+4) hits can lack a companion along one of the two axes at the same setup. Each ordered choice of starting mask and two companions contributes at most 8^v_r times the atom upper bound to the count. There are at most (u_t u_(t+4))² such choices. This is PooledCost.MaskClasses.two_classes with E = V_r.

Sum over the other classes and the size vectors, always dividing by 2^129. The first contribution is at most

    Σ (∏ u_j) min(1, min_t (1/u_t + 1/u_(t+4))) / 2^129.

The second is at most 4·3^32 · 2^(3v_r+1−H), since each u_t ≤ 3^16 and the whole unrestricted mask count is below 4·2^129. The first sum equals 118453795965701925162118850689 / 1298074214633706907132624082305024 by classcount.py and an independent cumulative count. For H > 3v_r+450, the total is below 913/10^7. The k = 1 bound is then below 2^(−128). The argument used one predetermined S1 row for each character and did not condition on any observed value of the row.

## Why a row pays for the count

For any linear observation of rank R ≤ 190464 the largest atom is q^(−R) ≤ 2^(1−32R). This costs the single bit in the probability formula, since 99·190464 < 2^31. For f complete slots of one active piece we may take

    C(f) = 256(24f−g(f))

for H. Indeed the product is marginally uniform by a short unit entry. These slots specify 8f of the 11g(f) native layers. Each of the remaining layers has at most 8^256 assignments. For the whole row r let D_r be the rank of the local observations from just that row. Completing a fixed pattern of full slots to all the row observations costs at most

    L(n,f) = 256 min(32g(n), 3(11g(n)−8f))

bits per piece, also allowing the trivial count of all field words. Thus H = 32D_r − Σ L(n,f) is valid. No independence between observed products was used.

If one active piece supplies all eight observed groups, call it an anchor. Consider revealing the other active products one at a time as **whole** products after that anchor. The anchor contributes C(f) to H. For each subsequent product look at its rank increment in the two big field factors together. An increment of two gives C(f), zero gives zero, and one gives at least min(32768,C(f)). Indeed after fixing earlier whole products the varying factor is uniform and projects bijectively onto either half of the product. For f ≤ 5 the observed full slots lie entirely within one half. For f ≥ 6 they determine an entire half. Use the first or last half according to the end supplying the slots. The conditional estimates are uniform in the earlier whole values, hence multiply by successive conditioning. The q conversion still costs just one bit because the total number of words used in this row is below 190464.

Here are precise instructions for the numerical implication in geometry.py. Suppose none of these H tests beats 3v_r+450 in its row. Discard any potential piece with C(f)>3w+450. For every remaining subset of active pieces per row, cap D_r by the minimum of

* 256 Σ g(n),
* floor((3w+450+Σ L(n,f))/32),
* the additional bounds for each anchor below.

For an anchor, enumerate the increments a_i of each other product relative to the anchor and their simultaneous increment s. Each a_i lies in 0,1,2 and max a_i ≤ s ≤ Σ a_i. With at most two other products, the first in an order gains a_i and the second gains s−a_i. Reject a profile if either order gives H>3w+450. For each surviving profile the rank is bounded by

    2048 + min(1024s, 256 Σ_(a_i>0) g(n_i)).

Those with a_i=0 are fixed by the whole anchor. The term 1024s counts the increment of whole products. Maximize over surviving profiles for this anchor. Finally maximize the row cap over active subsets and sum over rows to bound D.

A second cap uses the same V across all rows. Choose a scalar coordinate pivot set of V and count its pivots per complete position j. Multiply these counts by k to get numbers d_j at most 2048 with sum ≤ w. Vectors in V_r vanish off J_r so v_r ≤ Σ_(j in J_r) d_j. Let z_j count potential rows containing j after the C(f) exclusions. Then Σ v_r ≤ Σ d_j z_j. Its upper bound K is computed by filling the largest z_j first up to 2048 per position and w in total. Summing the row tests now gives

    32D ≤ 3K + 450·(number of potential active rows) + Σ L(n,f),

where all remaining potential losses are included. Use the smaller D bound and add 64 per potential piece with fewer than eight observed groups. This caps D⁺.

Both caps are nondecreasing in w. Every eligibility set expands, all available heights or row limits increase weakly, and occupancy can only increase. Interval bisection checks the upper endpoint cap against five times the lower endpoint. All three layouts give a strict bound D⁺ < 5w on 513 ≤ w ≤ floor(195072/5). That contradicts w = floor(D⁺/5). For w ≤ 512 any complete active slot already pays by C(1) = 5888.

## Edges without an active complete slot

With no complete active slot, D⁺ ≤ 2560 by the incidence count. If a low plane is readable in some active piece choose this slot alone. At a hit its possible low digit patterns number at most 16^w. For k = 2 this uses the projection grid of 256 possibilities per pair and dimension ≤ w/2. Each projected pair identifies its two digits by shortness.

Hits whose companion supports are all identical cost at most 2^(−98), since there are 31 signs per support. For two distinct supports, the two low patterns determine the original S1 slot. Use the low-digit argument of foldlaw/argument.md on each stride of 16 with Y = X^16. In the integer ring modulo Y^128+1, 1+Y is prime and its 128th power is associated to 2. The mask difference is nonzero modulo two, so divisibility of its product with a difference of candidate slots by 16 forces divisibility of that difference by eight. The coefficients lie in [−4,3], giving equality. Each edge piece here has just one slot, which has atom bound 2^(1−5888). Counting all ordered mask pairs and both low patterns costs at most 2^(129+8w+1−5888) more. Their sum with the singleton bound is below 2^(−97).

If no low plane is readable, only the one unreadable boundary contributes, with at most four active pieces, each the final slot of its product. The only observations are the last group of 256 raw coefficients of each. Here choose six rows with L ∩ Z_a zero. To see they exist, write n ≤ 4 for the number of active pieces and choose one nonzero witness vector from each nonzero L ∩ Z_a. In the constant-coefficient pairing these witnesses are combinations of the n root rows with multipliers supported on a common consecutive interval of length 256, since each observation reads the last 256 coefficients. Remove a common invertible monomial to get polynomials of degree ≤ 255. Every minor of the witness coefficient matrix has degree ≤ 4·255 < 1024. The matrix and every row subset have the same rank on the two big factors since either irreducible factor has degree 1024.

Let the root submatrix have rank r on the first factor. At most r witnesses are nonzero on that factor, by disjoint support. The remaining witnesses have independent images on the other factor, again by disjoint support. Their coefficient rows are independent there and hence also on the first factor, where they annihilate the root submatrix. At most n−r such rows exist. Thus at most n rows require omission. For the others a nonzero packed source has a unit entry, so no nonzero character can pull back to zero. This covers the empty-observation case as well.

After selecting the six rows, discard any already designated whole or split rows of halfrows/halves.md. Retain the first two of the rest in blocks 0 and 3, and the first three in the other six blocks, for 22 new physical residual images. Every such designation, including the ordering of the residual positions by band and row, precedes the draws.
