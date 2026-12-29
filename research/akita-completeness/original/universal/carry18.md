# A dependent raw donor by differences of radix digits

This extends [full18.md](full18.md) to cases where every aligned raw half-product is determined by its six peers. Assume the weak or damaged lift. Under the test below the 126 high products of [outerbands.md](outerbands.md) and all six high products of X₂ row 18 are jointly uniform through every remaining product, all X₂, the L2 selection, response and openings and the first 256 big slots. The combined price is below 2⁻¹⁷⁴. In particular this supplies the two missing tiles of [lastpair.md](lastpair.md) conditionally through all the other products.

## Test before setup

Use a union of aligned 256-word groups of the raw positions in row 18 as in [grouped.md](grouped.md). Each has eight planes and occupies sixteen ordinary cells. On exactly these groups take the six peer readings of rows 16,17,19,20,21,22, before digit expansion. All seven vectors are linear maps of the 256-position setup prefix. Partition the six peers into two classes. Choose **7168 individual target words** in the selected groups. Require the map to these words to be onto on the kernel of either class of peer readings separately. In both tests keep the class's entire readings on the selected groups. The two sections need not agree. No other F values are retained for this test.

For instance select seven half-products among t=20,…,28, using the same half conventions as full18.md and distinct t. On either big sign require the seven F rows independent through the corresponding seven peers per row of the first class. Do the same for the second class, possibly on the opposite sign. This suffices by the bijection from one pure sign to either coefficient half. More generally a common set of 7168 pivot words can be tested on the two scalar images. The test allows the target to be a sum of a peer from each class, with independent summands. No general price for failure of this input condition is asserted.

## An atom bound for differences

Write f for the eight balanced radix-16 digits of a single field word. For uniform independent field words z and δ,

    E_δ max_a Pr_z[f(z+δ)−f(z)=a] < 1/8.

The differences are ordinary integers. Enlarge the two representatives to the complete eight-digit interval when counting the numerator. For difference vector a the number of pairs is bounded by the product of 16−|a_i| over its eight digits. Their integer difference is congruent to δ modulo q. With δ in [0,q) the two main integer differences are δ and δ−q, since q=16⁸−99 and the largest difference is 16⁸−1. At the very ends one more representative can occur, namely δ+q for δ<99 or δ−2q for δ>2q−16⁸. To cover these endpoints charge 198 additional residues each at cost q.

Here is the finite bound on the first two possibilities. Their ordinary low eight digits modulo 16⁸ are those of δ and δ+99. Process a residue d one digit at a time, from low to high. For the first i digits keep the maximal weight x for their ordinary sum and y for that sum minus 16ⁱ, starting at (1,0). On reading digit d update by

    (x,y) ↦ (max((16−d)x,(15−d)y), max(dx,(d+1)y)).

These are precisely the choices of signed lift of the next digit, including the incoming carry. The maximum of the final two states bounds either final sign. Sum over the entire range [0,16⁸). For a low four-digit block k with k+99<16⁴ both possibilities have identical remaining digits. Start those digits at the coordinatewise maximum of the two states for k and k+99, using monotonicity. For the other k sum the two bounds separately, as adding the carry permutes the high block. Propagate counts of equal states for the four remaining digits. [carry18.py](carry18.py) gives an upper sum of 2202040163651789312. Even adding 198q, dividing by q² gives less than 1/8. For independent vectors the expected maximum atom multiplies across the words.

## Two independent translations of the earlier setup law

On the actual high-band directions restrict to the selected ordinary cells in one band and one small sign K. Hold the formal D₀ and the eight other products of rows 12,13,16,17,19,20,21,22. Correct all other root readings outside the ten bands. As in full18.md it suffices to prove surjectivity on this sign for the target, for each band and sign. The remaining 126 increments are then added through all nine rows.

Price failure on the original uniform prefix, fixing the root proposal and L1 point. Identify the dual of K with K by trace. Divide a failing relation by its nonzero target coefficient λ in K. The target array on this sign then lies in the K-span of the eight other arrays plus λ⁻¹D, where D is the fixed scalar pullback space from formal D₀. Its dimension is at most 447 because every changed width-256 polynomial is divisible by the opposite degree-64 factor. No later observations are imposed in this count.

Let k≤3 be the size of the smaller class. Use a section varying the target words by x while fixing this smaller class, and another varying them by y while fixing the larger class. Start with an independent uniform prefix and add these two linear changes for independent uniform vectors x,y. The result is again uniform. Fix the initial prefix. Then the k smaller-class arrays depend only on y, the others only on x, the two openings are fixed, and the chosen target words have the form c+x+y. Other target words need no law.

Whenever failure occurs, choose one normalized relation, recording λ and the k coefficients of the y-only arrays. At fixed y sample x and x′ independently. If failure has probability p averaged over x,y at this initial prefix, both fail with the same record with probability at least

    p² / q^(64(k+1))

by Cauchy applied to the record masses and then averaging over y. Subtract their relations. The y-only arrays cancel. At fixed x,x′ the resulting target difference lies in a K-span of dimension at most a=2(6−k)+2 plus λ⁻¹D. The span now uses only the x and x′ arrays and the two fixed openings.

Allow q⁶⁴ possibilities for λ again since the record could depend on y. For each λ choose at most a determining cells for the K-span. The target difference on any one such cell comes from 128 digit differences, so it has at most 31¹²⁸<2⁶⁴⁰ choices. After specifying these cells the remaining affine dimension over the prime field is at most 447 by injectivity on the K-span. A projected scalar coordinate of a packed difference has at most 61² choices since packed sums and differences involve at most two digits. Thus there are at most

    q⁶⁴ · 2^(640a+12·447)

possible projected arrays independent of y. Each recovers the entire integer digit differences by shortness and invertibility of packing. Indeed differences of two possible packed differences have magnitude at most 60 and 2·60²<q.

Conditional on x,x′ the words c+x+y are uniform and the translation is δ=x′−x. The array list can depend arbitrarily on x,x′, so bound its probability by its size times the largest atom at that δ. Averaging over x,x′ gives the preceding difference bound with 7168 words. Consequently

    p² ≤ 2^(2048(k+2)+640a+12·447−3·7168) ≤ 2⁻⁷⁸⁰.

The price over all six bands and two signs is below 2⁻³⁰⁰. Together with outerbands.md this proves the statement on the original good leaves. The argument only needs the two indicated shifts of the original uniform prefix in the pricing step, even if their images overlap.

## A classification from the two full ranks

Let P be the sum of the two ranks of all 65 F rows on the full prefix. The full conditional conclusion is automatic at **P≥113**. Already at **P≥108** it holds unless either row 18 vanishes structurally or there is a **single fixed peer row** u such that at each t=20,…,28, on each big sign, F[t] and F[t+8(u−18)] are both zero or proportional by a nonzero field scalar. The scalar may change with t and with sign. This last case is only an exception to the sufficient proof. The test still applies at smaller P or in the exceptional case, if its explicit hypotheses hold.

To prove this, start with S={16,…,22}. Remove any row r having a coloop at one aligned strip on either big sign among S. Here strip i=0,…,8 uses row indices

    a(r,i)=4+8(r−16)+i.

A coloop means the corresponding F row increases rank over all the other rows of S at that same strip. The full18.md proof applies at that half, through the remaining raw rows and both opening rows. These removals are rank tests before observing the setup. The actual increments are added in reverse order after treating any surviving target. If row 18 is removed the proof is complete.

Otherwise at termination take either big sign. Each strip admits a dependence with **every coefficient on S nonzero**. Indeed no coloop means each individual coordinate can be nonzero in some dependence. The union of at most seven proper hyperplanes cannot cover the dependence space over this field. Strips 1,…,7 have disjoint index sets, also disjoint from strips 0 and 8. The latter two supports are different translates of the same nonempty finite set, so the two chosen dependences are independent. These nine independent dependences force P≤112.

If |S|=1 the target is zero. If |S|=2 one gets exactly the indicated common peer exception. Otherwise partition S minus the target into two nonempty classes with one peer in the smaller class. For one sign of rank p there are e=65−p−9 further dimensions of dependencies after the chosen nine. On strips 0,…,7 restricted to S there are at most e extra dimensions beyond the eight disjoint chosen dependencies. Indeed the omitted ninth involves the largest index of strip 8, outside this set. Discard at most e of these eight strips on this sign to remove all extras. One way is to quotient the coordinates in each strip by its chosen line of dependencies and select pivot coordinates of the remaining dependence space in the direct sum. Discard the strips containing these pivots. On the remaining strips all dependencies are generated by the chosen individual lines.

Discard the union of the excluded strips for both signs. At P≥108 at least 8−(112−P)≥4 strips remain. For either class of held peers, each retained strip supplies its target independently through that class on both signs. The only possible relation on the strip involves a peer outside the held class. There is no cross-strip obstruction, and no words of discarded strips are observed in this test. Thus all target words in these strips are simultaneously free while holding all chosen peers in those strips. Use both halves of each interior strip, and just the second half of strip 0 if present. This gives at least seven halves.

Apply the preceding difference argument on the surviving rows, then add back the removed rows by full18.md. The k=1 count still works since omitted peers require no coefficients. Seven copies of the full18.md price and the carry estimate fit within the same joint allowance with outerbands.md.

## Strengthening the classification to P≥105

The same classification holds at **P≥105** with the same final charge. Continue to remove rows until either 18 has been removed or at most two rows remain. At a step with no coloop and m=|S|−1≥2, the following argument removes at least one more row. We use k=1. The necessary numbers n of 1024-word halves' worth of coordinates for m=2,3,4,5,6 are respectively 5,5,6,7,7. Indeed retaining the exact counts above, with a=2m, gives

    p² ≤ 2^6144 · 31^(128·2m) · 61^894 · ((2202040163651789312+198q)/q²)^(1024n) < 2⁻⁴⁴⁸.

The checker uses integer powers. Even seven calls on six bands and both signs together cost less than 2⁻²¹⁰. Use all the available positions of strips 0 through 7 in the high-band setup test, projecting the recovered differences to just the specified raw word coordinates. The shifts below may preserve full peer readings even on the unused first half of strip 0.

### The residual equations

On each big sign keep the strip-0 through strip-7 readings of the current S. As above take one full-support relation per strip. Rescale each reading by its nonzero coefficient in that relation. The resulting vectors v_r of eight entries over the big sign field obey

    Σ_r v_r=0,     Σ_r D_r v_r=0.

These equations describe the entire attainable image if the D_r are the blocks of a basis of the remaining relations modulo the chosen eight. Use e₊,e₋ for the numbers of extra equations on the two signs. Then e=e₊+e₋≤112−P≤7. Indeed the relation on the omitted strip 8 always uses a coordinate outside the other eight. The two sign systems are independently attainable by the CRT. Rescaling in this description is for linear algebra only. The raw coordinates used for digit differences always come from the original unscaled readings.

### Four or more peers

Take the target r=18 and subtract its matrix from every matrix, so D_r=0. For a peer i let one shift use only i and r, and the other use all rows except i. On a fixed sign let E_i be the space of equation coefficients w with D_jᵀw equal for all peers j other than i, and E₀ the space with equality for all peers. Here 0 is just a label for the common space. In the quotient by E₀ any m−1 spaces E_i/E₀ are in direct sum. In fact compare the image at each included i with that at the omitted peer. Only the ith summand can contribute to the difference, and equality puts this summand in E₀.

For the first shift the annihilator of the attainable target v_r is the image of D_iᵀ. For the second it consists of the common values D_jᵀw at j≠i for w in E_i. This follows by factoring a functional of the sum through the residual equations. For w in E₀ the common value already lies in the first annihilator. Thus the intersection of the two attainable target spaces loses at most the number of extra equations plus dim(E_i/E₀) on this sign.

Choose i minimizing the sum of these excess dimensions on both signs. The direct sum property bounds this sum by floor(e/(m−1)). Undo the target rescaling and combine signs. The same target subspace of scalar dimension at least

    (16−e−floor(e/(m−1)))·1024

is attained by either shift. Dropping the first half of strip 0 loses at most 1024. Choose determining word coordinates of the remaining image to get the indicated n. These are common independent target words with the required two disjoint classes of peer changes.

### Two or three peers

Choose three rows of S. Vary only these, in pairs, holding all other rows fixed. The three pair differences of their residual matrices, in cyclic order, sum to zero. A shift varying just rows i,j uses v_i=−v_j in the kernel of D_i−D_j. Work with columns labelled by sign and strip, with the two sign matrices in separate blocks. All rank and basis operations below are separate on each sign and their sizes add. Take a matrix of maximum combined rank d≤e among the three differences and a column basis of size d. On those same columns one of the other two matrices has rank at least ceil(d/2) because their sum is minus the first. Extend its independent subset there to a basis. The union of the two chosen bases has size at most d+floor(d/2)≤10.

The two corresponding pairs share a row r. Remove this row first. Each shift varies only one other row besides r, so one may take that single row for the smaller class and assign all unmoved rows to the larger class. Outside the union of the two bases both shifts permit arbitrary target entries in the sign and strip coordinates by correcting on their respective basis columns. This remains true after undoing the separate target rescalings. Consequently there are at least 6·1024 common independent scalar sign coordinates for the two images.

For clarity, common independent *ordinary word* coordinates of at least the same number exist before dropping the endpoint. Apply the finite matroid intersection min-max theorem to the coordinate functionals on the two target images X,Y over the prime field. It gives maximum common independent size

    min_T rank(X projected to T) + rank(Y projected to the complement of T).

Here T ranges over the 8·2048 ordinary coefficient positions. Each term is submodular in T. Both target images are invariant under simultaneous quarter turn on every strip because each is a sum of big-sign subspaces. The simultaneous permutation interchanging coefficient halves therefore preserves the objective, the signs on the swapped coordinates being immaterial. Intersect a minimizing set with its swapped set. This is still minimizing by submodularity and is a union of matched coordinate pairs. On these whole pairs change basis to the two big-sign coordinates. Neither rank changes. Each of the common independent sign coordinates counted above then contributes one to the lower bound on the sum, using X on the chosen pairs and Y on the others. This proves the claim. Deleting the missing first half of strip 0 leaves at least 5·1024 ordinary coordinates. This final step is needed because correcting on a pivot of the opposite sign could affect an ordinary half on its own.

After any removal restart the coloop test on the smaller set. All row choices, subspaces and coordinate choices depend only on F. If the target has not been removed at the end, the one- and two-row alternatives are precisely the exceptions previously listed.
