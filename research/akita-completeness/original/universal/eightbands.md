# Keeping both the low digit and the integer response

Fix any request, ordinary query and root proposal before the shared setup of [Stock.Challenge](../Challenge.lean). Take any row r from [sevenbands](sevenbands.md). Measure the scalar deficit δ of its 190,464 readings T on C. For every position of these dependencies the following bounds suffice for **eight simultaneous T₂ images** in that row on the fresh law.

| r | sites n | observations h | any dependencies | all relations on ≤2δ words |
|---|---:|---:|---:|---:|
|0,3|45,056|88,064|248|3,273|
|1,4,10|45,056|86,016|208|2,743|
|2,5,11|43,008|86,016|214|2,823|

The last two columns give upper bounds on δ. On the last column count the union of the supports of the linear relations, including any individual zeros.

**Which hypothesis is eliminated?** On rows passing this check, use eight primary bands with no separate exceptional-multiplier estimate or assumption about which words are dependent. This replaces the full rank in sevenbands and the prescribed zero or duplicate pattern in [frame7](frame7.md) for these rows. The localized version can handle a complete packet of missing scalar ranks. It does not cover every request or price the residual tail.

Choose the bands by the minimum-drop order in [resample](resample.md). Fix the prospective L1 masks as well. Except on a common mass below 2⁻¹⁷² over the setup, on L1 passage each qualifying row has the following comparison. Nonnegative tests of its eight images are dominated by the independent uniform field law. No joint law between rows or retention of other observations is required. As in [outputlaw](outputlaw.md) this is a submeasure after one fresh L0 and L1 proposal, with a separate transfer for the selected nonce law.

## An affine estimate

Use the columns c where the low plane of the L1 response occurs in r or both the middle and high planes occur. There are n scalar positions in these columns. Write z for the integer response at all n sites and l for its low digit modulo 16, balanced into [−8,7]. Use this definition even off passage. Every contribution outside the native part of [sevenbands](sevenbands.md) is fixed at these columns.

For any fixed system of k independent affine equations over the prime field on (l,z) one has

    Pr[system] ≤ 2^(−5k/4 + 1.04n/11 + cost + 2).

In fact rank u on the z part gives the possibly stronger coefficient −4(k−u)−5u/4. Eliminate z from k−u equations. By ordinary pivots at most 16^(n−k+u) choices for l remain. At each fixed l the z test is a system with frequency space B of dimension u. Write φ(y)=E exp(2πi y·z) for the true characteristic function. By orthogonality for z modulo q and its low digit modulo 16, followed by the triangle inequality, the bound to evaluate is

    16^(u−k) E_{b∈B} Σ_{t∈(ℤ/16)ⁿ} |φ(b/q+t/16)|.

This reduction also applies at u=0 and u=k. It avoids having to bound the largest probability of an individual three-plane array.

### Removing arbitrary linear relations

The true T readings are uniform on a prime-field linear subspace with δ-dimensional annihilator R. Each reading feeds a list of distinct digit positions in a single raw row. For fixed y the phase factors over the individual words, up to a fixed phase, by linearity of [Stock.response](../StockSource.lean) after digit extraction.

For a cost of 32δ simply bound the subspace measure by q^δ times the independent field law before the Fourier estimate. Or, if the entire support of R has size at most 2δ, fix the words of the support, leaving all others independent uniform. The cost in this case will be only 21δ/8.

More generally let H be any set of words to fix and project R onto the other words, obtaining R′. At each possible fixing the remaining vector is uniform on a translate of the kernel of R′. Choose any two disjoint column bases P,Q of R′, allowing empty bases at rank zero. The proof of [matroid](matroid.md) with all words eligible always permits a choice with |H|+|P|+|Q|≤2δ. Write Rᵢ for the projection of R′ onto the nonbasis words in raw row i and D for the total number of digits used in the n sites on H,P,Q, counted **before** mask multiplication. Then use

    cost = (5.25D + 32 Σᵢ dim Rᵢ)/44.

Indeed expand the affine restriction by orthogonality. Its density cancels the normalization of the sum over R′. A term at γ∈R′ is a product of normalized single-word Fourier coefficients with word frequency γ, times a translation phase. Take the maximum modulus of each raw row's nonbasis product over the possible projected γ in that row. Sum the remaining basis products by Cauchy–Schwarz. Each of the two sums of their absolute squares is one. Projection to the corresponding basis is bijective and each single-word function has modulus one, so this follows by Parseval. Thus |φ| is bounded by the product of row maxima. The possible modulations of the nonbasis words must be included. There is no general domination of one modulated coefficient by its unmodulated value.

### A count for each raw row

Use Hölder on the sum over t and average over b with one exponent 44 per row. Bound each maximum to power 44 by a sum over Rᵢ. Fix the modulation in that sum.

Let S be the sum of 22 copies of the raw digit array before mask multiplication minus 22 more, each copy drawn independently with the remaining words uniform. Set the missing positions to zero. Let M be the block matrix applying the fixed L1 mask of this row to all the columns of the array. The product to power 44 expands as 22 copies and 22 conjugates. The modulations contribute only unit phases. By character orthogonality the sum over t and average over b, after dropping these phases on the indicated event, are at most

    16ⁿ Pr[MS=0 modulo 16 and MS∈B^⊥ modulo q].

M is invertible modulo 16 by odd weight and the power-of-two length, and over the prime field by [rankcarry](rankcarry.md). Thus the first condition says S itself is zero modulo 16. The second imposes u equations. This is why positions of the missing digits are counted before masking.

Enlarge each remaining word to the centered 32-bit grid, with density at most η=2³²/q per word per copy. After the 44th root the total factor is at most η^190464<2. For every word first expose the ten lower digits, then the top digit. The lowers are independent eight-way letters. Conditional on them the top is a translated four-way letter. Digits not used may still be exposed. Take rightmost pivots in the u equations in this order, including the missing positions. Each pivot fixes one coordinate of S modulo q given all the earlier coordinates. The width is at most 44·7<q, so it fixes at most one integer value.

The following prices include the factor 16 per site. At a present lower digit a pivot costs at most 2^(−1.25) and a nonpivot costs at most 1+10⁻⁸, using the largest residue probability modulo 16. At a top digit the corresponding factors are at most 2^(−.21) and 2^.04. These are the largest individual or residue sums of the coefficients of (1+…+X^(a−1))^44, scaled by 16/a^44 for a=8,4.

Thus each top can be charged 1.04 extra bits, each missing position 5.25, and the small nonpivot factors together less than one bit. The number of tops averaged over the 44 rows is n/11 by the raw chunk schedule. Applying the counts successively, taking the geometric mean and including the projected frequency counts yields the stated bound. In the localized case D≤11·2δ and the modulation spaces vanish.

## Application to eight bands

On a pass take the following h observed quantities, linear over the prime field in the digits of the response row. Keep l wherever present and z on each full column, by recomposition with weights 1,16,256. On a column carrying just the middle and high, take their sum with weights 1,16, which is (z−l)/16. These quantities are h independent linear forms in the formal variables (l,z). The affine estimate includes the low digits used internally on this last column even though they are absent from the multiplier.

Use the minimum-drop choice of [resample](resample.md) on W′=W+G⁶⁴W, with W the scalar space of T in the setup dual and G the negacyclic shift of each large slot. At each choice through the eighth the dimension supported on the chosen band after projecting away the previous choices is at most

    a = floor(min(195072−δ, 5(190464−δ)/4)/3).

For a fixed nonzero output dual active on both small factors the condition of rank failure through this dual therefore puts the packed multiplier in a subspace of dimension at most a, by invertibility of the small multiplication. This imposes at least h−a independent equations on the observed quantities. For a dual on just one small factor use the pure-space argument of resample. Its supported dimension for W is at most floor(a/2), because the pure space and its shift by 64 have zero intersection and both are accounted for in W′. By [one-sign unpacking](suffixrows.md) the logical pairs project to x±ιy up to an invertible change of coordinates, with ι²=−1. The same sign is used throughout.
Consequently the selected quantities in those pairs still give h/2 independent formal observations, so impose at least h/2−floor(a/2) equations on (l,z). This count uses linear projections only. It needs no commutation between the L1 mask and a small-sign projection.

In each case use the pass only for the implication to the equations, then drop it in applying the affine bound. The two dual counts are at most 2⁴⁰⁹⁶ and 2²⁰⁴⁹ respectively. [eightbands.py](eightbands.py) checks at least 180 bits after each count. The total over the two types, eight choices and eight rows is below 2⁻¹⁷².

At fixed T the multiplier is determined. On the retained fibers one corrects each product while keeping T and all earlier chosen bands, hence the eight products jointly have the uniform law on the uncut fiber. Drop the remaining indicators in each nonnegative comparison. No further sampling, protocol change or additional byte is used.
