# Pricing 160 L2 opening cells in the original L3 estimate

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

Use original/l3/{earlier,spectrum,tiles}.md, the T₁ comparison of original/rank/donor.md, and the field, packing and endpoint estimates in opening.md. This is a written joint bound on the stock ideal experiment at fixed input and query. It changes neither the acceptance rule nor the nonce law.

## Statement

Use m=11 of the designated donor rows of X₂ among 16,…,28. Use conditions 1 and 3 of original/l3/earlier.md, including the alternative on each high plane and the same selected-mask conventions. Keep the donor comparison assumptions, with an allowed earlier exceptional mass below 2⁻¹⁵¹. Choose one row of the next table. Replace condition 2 of earlier.md by just

    Σ_{j=0}^{79} L₅(oⱼ) ≤ B,

where oⱼ is the actual opening cell energy and L₅ is the price defined below. No other opening cell is tested. Then the joint probability of reaching L3, meeting the indicated tests and exhausting the L3 trials is **below 2⁻¹⁴⁵**.

    g       a       B     price in batch 1, max    price in batch 2, max
    32      8.5     36             30.19036                30.03105
    64      5       75             33.79042                33.63085

The recordings check only the opening profile. For instance g=32 allows every one of the first 80 energies up to 5600 or much larger individual energies on compensated profiles, and allows all 160 remaining energies with no constraint. The opening test has moved entirely to the ten rows from the preceding Z₁ response. The theorem leaves its exceptional mass, earlier test failures and other risks unpaid. It is not an assertion of the same bound conditional on an arbitrary measured opening.

## Prices and the order of observations

Use b=512/g. For n image cells and a known additive contribution r let

    F(n,r,x) = (E_grid[1{Tₙ≤tₙ} 2^{a C(Tₙ+r+x)}])^(1/b),

with the independent image energy Tₙ, cutoff tₙ and certified price C of earlier.md. Let L(n,r,b) be the base-two logarithm rounded upwards to 1/100000 of the bound on E F(n,r,Wⱼ+Wⱼ₊₅₁₂) supplied by propagate.average(11,n,r,a,b) in units 2⁷⁴. The script proposes an upper logarithm and proves it sufficient by a reciprocal exponential comparison, incrementing if needed. For use as a deterministic test one may equivalently take the least nonnegative multiple of 1/100000 passing that comparison. Define

    L₅(v)=L(5,3250+50⌈v/50⌉,b),
    L₄(v)=L(4,3474+50⌈v/50⌉,b).

Here 3474 includes the binary cap 224. All rounding of the energy before entering the kernel is upwards. No monotonicity of a numerical spline with respect to its parameter is needed.

Apply the conditional T₂ estimate first. As in earlier.md pay the high-frequency risk and the grid cutoff risk. In the 88 columns corresponding to the eight openings of each donor row (indices j=8r,…,8r+7), also exclude T₄col+oⱼ>t₅, where T₄col here denotes the four T₂ cells in that column. This is an auxiliary cutoff on the **sum** of four image energies and one opening cell. It will be priced below. Set each donor-column kernel to

    (E_grid[1{T₄col+oⱼ≤t₅} 2^{a C(T₄col+oⱼ+3474+x)}])^(1/b).

The original t₄ cutoff may be dropped inside this kernel after applying the additional cutoff. The projection condition on T₂ still asks only for the original images. With these changes the same group Hölder and Markov argument gives the product of the kernels with factor η^(128·300) 2^(−.975 ag), where η=2³²/(2³²−99). This upper bound is taken at fixed earlier observations including the actual common L2 point. Charge Hⱼ>3250 on the permitted high-plane alternatives by the argument of earlier.md. The Hⱼ≤3250 assumption is already used pointwise in the displayed kernels.

Drop later test indicators as in earlier.md and apply its selected L2 proposal comparison. Then use the donor comparison with the other X₂ cells frozen, making the raw digits in each of the eleven blocks independent uniform on [−8,7]. Hold the prospective masks fixed and retain the autocorrelation bounds of earlier.md. The high-frequency and other risks are priced outside the kernel calculation. The ten independent K coordinates of the L2 opening endpoint are fresh before this comparison, since they enter neither the preceding searches nor L2 admission. They can be frozen when using the T₁ comparison, whose chosen blocks and earlier comparison distribution do not depend on that fresh point. Never assert that the opening is independent of the selected response.

## The donor rows at a fixed endpoint

Write Q=(2³²−99)⁴. Use the ten-axis calculation in opening.md. Protect the same subcube of input positions in all eleven donor rows. In the ordinary case take [320,384). If a single Boolean axis is among the bottom six, restrict this face to the surviving half. For a single Boolean axis among the top four, keep the face when it survives, otherwise use the following face starts for lost axes 6,7,8,9 respectively: 384,448,240,832. Use length 64 except at 240 where the length is 16. This selects entire surviving subcubes. Every protected position p has j=p mod 512 at least 272, except for the length-16 choice where 240≤j<256. Thus no protected position feeds a W term at an opening column. The residues j are all distinct within each chosen face.

Each logical K lane of the opening over these positions has squared characteristic mean at most 16⁻⁴ per available position, with the comparison bound D on its chi-square divergence as in opening.md. At a fixed endpoint all lanes and targeted rows use disjoint uniform digits, so their divergences tensorize even though the endpoint is common. All other cells affect only translations. The script uses the recursion on the full subcube of size 64,32 or 16. The probability of two or more Boolean axes plus E D on the remaining points is <2⁻¹⁸⁴. Discard these multiple losses and D>2⁻²⁴, costing <2⁻¹⁶⁰ before any proposal multiplier.

To price the additional cutoff, return to a single column on a good endpoint. The conditional T₂ density has already been charged. For one donor-opening row the field density has chi-square divergence ≤(1+D)^32−1≤64D. On an independent uniform field row the cutoff probability is at most η^128 2⁻¹⁶⁰ by comparison to the completed five-cell grid. Cauchy on the likelihood and then on the point gives total price at most

    η^128 2⁻¹⁶⁰ + √(64·2⁻¹⁸⁴ η^128 2⁻¹⁶⁰) < 2·2⁻¹⁶⁰

per additional cutoff before common density and selection factors. No product of the rare cutoff cost with a later conditioning probability is used.

For the main product freeze all donor positions outside the protected face. Within the face use Cauchy to split the product of F on protected response columns from the product of all 88 donor-opening kernels. For the former, the paired W at each protected residue j may require the other position p±512 as well. Leave **that partner unexposed** during the split and do the Cauchy step jointly over both positions per residue. All remaining W terms stay fixed. The first Cauchy factor now integrates the usual independent W pairs with exponent 2/b, giving exactly the spline calculation at b/2, followed by the square root. In the second factor freeze the partner positions as translations before applying the endpoint comparison. A second Cauchy on the likelihood against uniform field rows, followed by the full-grid comparison, costs a factor at most 1.001 since

    η^(128·11) (1+2⁻²⁴)^(32·11) < 1.001.

This leaves the fourth power of the product of the donor-opening kernels under the fourth root. On this last grid all eight lower planes are independent across the eleven openings, by the radix-16 representative rule. For each affected column let Y be its inner expectation before the exponent 1/b. Then (E Y^(4/b))^(1/4)≤(E Y)^(1/b) since b≥4. With the augmented cutoff the latter is exactly F(5,3474,x), now at a fixed outside W pair. Thus the 88 opening cells have been absorbed as additional independent image cells in these bounds. The other 152 openings do not read any donor row.

All unprotected response terms can now be charged by the original one-column spline. Put c=L(5,3250,b), d=L(5,3474,b). The non-profile costs in bits, before the common factor 1.001, are

    base = (88+32)d+240c,
    fee  = max(0, 64(L(5,3250,b/2)/2−c), 16(L(5,3474,b/2)/2−d)).

These bounds are uniform in the remaining translations and in the common point. The unabsorbed prices are the sum of L₅ for the first 80 columns and L₄ for the other 72 columns in rows 10,…,29 that are not donor rows. Drop the first sum after using its test.

## Averaging every remaining four-image price

Use the increasing convex piecewise-linear upper bound L on L₄ at all integer energies up to 14336. The knots are 224i², 0≤i≤8. The code raises the initially tabulated knot values to enforce nondecreasing slopes, then raises them all by a common correction sufficient for every upper rounding interval. This uses only the spline upper estimates at integer steps of 50.

Each of the nine remaining rows consists of sixteen logical lane pairs, each with eight physical scalar outputs y₁,…,y₈ of common weight w=1 or 2. The row total weight is 224. For a field word y put

    u=9/8,     f(y)=2^{u Σ_{j=0}^7 L(224 digit(16,j,y)²)}.

Convexity of the exponential of a convex sum gives the following pointwise bound. The product of the 72 prices, in multiplicative units, is at most the weighted mean of ∏_{i=1}^8 f(yᵢ) over row-pair choices, with weight 8w/(224·9) per choice. First average the nine row vectors and then the lane-pair vectors in each row. Specifically, the energy at a digit in a single pair's vector is (224/8)Σᵢ digitᵢ². A further Jensen application within the pair gives the stated product. This argument does not assume independence of different rows or pairs.

It remains to bound one pair in eight words using its actual common multilinear endpoint. Define M(t)=E_grid f(y)^t and C=max f, where the maximum can be upper-bounded by 2^(8uL(14336)). A constant scalar in the opening has magnitude at most 16, by its value at any input vertex, since X₂ cells are packed radix-16 digits or bits. Such a scalar has only its first two digits possibly nonzero, with magnitudes bounded by 8 and 1. The code checks f(y)≤M(1) there.

If both logical K lanes of this pair are constant polynomials, the desired bound is immediate. Otherwise choose an axis on which their derivative vector is nonzero as a polynomial. Regard the eight physical outputs as affine functions of that uniform K variable t with the other nine axes fixed. Their linear parts have the form Tr(αᵢ t) where αᵢ is a K polynomial in the other axes of total degree at most nine. This follows by applying the fixed trace functional on each lane to its derivative times t. For the k coefficients αᵢ not identically zero, exclude their zero sets at total probability ≤72/Q. On the rest these k linear forms have rank four over the prime field. Indeed multiplication of a nonzero K vector by a variable scalar is injective, and the physical packing map is invertible. In particular k≥4.

Choose any four of these forms giving a basis, and group the k forms by their highest nonzero basis coordinate. Integrate from the last coordinate to the first. For a group of s forms, each scalar has a nonzero slope on that coordinate and hence is marginally uniform over the prime field at every fixed earlier coordinate. Hölder costs ≤η M(s) for that group, uniformly in translations. There are four nonempty groups. Their combined cost is at most η⁴ M(k−3)M(1)³ by log convexity, since the sizes sum to k.

The other 8−k forms have identically zero derivative in this axis. After the uniform bound above they can be integrated over the other axes by equal-weight Hölder or AM-GM. A nonconstant scalar is uniform except on an auxiliary set of probability ≤9/Q, by choosing a nonzero derivative axis as in bias.md. Thus this step costs at most η M(8−k) plus (9/Q) C^(8−k) if the remaining set is nonempty. The constant-scalar case follows from f≤M(1). On the error term one may use the trivial cap C^k for the first k factors, by taking the minimum of that cap and the group bound before expanding. Since M(k−3) M(8−k)≤M(5), the total price for one pair is at most

    η⁵ M(5) M(1)³ + (81/Q) C⁸.

This also dominates the all-constant case. The extra η in this formula simply pays the remaining group when present. The bound uses the fact that the logical lanes are K polynomials, and does not treat their individual prime-field components as K polynomials.

## Arithmetic

In early.py the base, fee and upward log of the last display in bits are respectively

    g=32    46.38       1.27392      35.40443
    g=64    53.97120    1.59648      35.20639.

After adding B the total is at most .975ag−146. The original factors η^(128·300), η^(2048·110) and the L2 selection factor are each ≤1.01. Including the extra 1.001 above, the total joint price is bounded by

    2⁻¹⁵¹ + 2⁻¹⁶⁰
    + 1.01⁴ (2⁻¹⁵⁵ + 512·2⁻¹⁶¹ + 2⁻¹⁴⁶ + 2⁻¹⁴⁸ + 512·2⁻¹⁶⁰ + 88·2·2⁻¹⁶⁰)
    + (.975)⁴⁰⁹⁶ < 2⁻¹⁴⁵.

Use python3 -B early.py [recording_directory ...] beside law.py. This uses the propagation and spectral programs from [the L3 directory](../l3), whose underlying lemmas and checks remain prerequisites.
