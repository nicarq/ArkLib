# Three additional high rows by decoding the repeated root suffix

Use the nonzero repeated block of [high42.md](high42.md) with arbitrary packets, ordinary query and returned root proposal. Write U for setup in big positions, W for the eleven sums by residue on [0,1408), t for the one native product, A for the upper product with Z₀. Put J=[256,640), L=[640,2560). All tests below are before observing setup.

* Require every change on J to admit a correction on L preserving W,t,A. This is image inclusion for these three maps. Requiring it just on the positions used below suffices.
* On the kernel of W,t supported in [256,2560), require scalar rank at least 551 for A.
* For row 8 only, require the D₀ reduction onto on the kernel of t supported in [256,2560).

Then in addition to the 42 simultaneous products of high42.md, one can include **all six high products each on X₂ rows 6,7,8**, retaining the first 256 big slots, all earlier readings through X₂ and every remaining T₂ product, at total joint cost below **2⁻¹⁵⁴**. If only the first two tests hold include rows 6 and 7. There is no claim that the tests always hold. This concerns the projection before either B₂ measurement. Run [high68.py](high68.py).

An easy sufficient condition for the first two tests is that the ordinary polynomials Z₀[j] for j≥1408 have gcd one and one has degree 2047 over the base field. Indeed they generate every formal polynomial through degree 4094 using coefficients of degree at most 2047. Reduce modulo the degree-2047 polynomial, take Bézout coefficients reduced modulo that same polynomial and finish by division. The reduced product equals the aggregate expanded mask times t. That mask must be a unit since the reduced product ranges over the ring. Thus any pair t,A is attainable here. Correct W first in [640,1408). Under this condition the third test needs only a nonzero common root opening. Its repeated short digit stream has a nonzero width-256 unit in [256,1408), permitting arbitrary reduction, and t is corrected further out.

There are also intrinsic statements without the first test. In the matrix of X₂ on either small sign add rows 8,7,6 in that order after all rows below 23 other than these three. Row 7 adds a dimension **without any of the tests**, row 8 under just the third, row 6 under just the second. The statements concern the indicated predecessor sets even if a different increment fails. Their joint exception is below 2⁻¹⁶⁸.

## The common full formal B₀

At fixed t, U on [0,256) and the full formal D₀, the common formal B₀ is uniform on its 511 potentially nonzero coordinates except on joint mass below 2⁻¹⁶⁹. No input test above is needed. Each of the eight slices uses the same t repeated 128 times and the same 11264 setup chunks. At fixed t choose eleven free big positions of distinct residues modulo eleven in [256,1408). The multipliers there are a permutation of the eleven big digit slots of t. Preserve t and formal D₀ at cost at most 2048+511. The constraints on increments are fixed independently of t.

For a nonzero scalar functional of B₀ let r be its width-256 Hankel rank. The transpose on the 88 chunks of digit multipliers has rank at least

    R = ceil((88·256−2048−511)r/256)   for r<128,
    R = 88r−2048−511                   otherwise.

The first line uses the chunk shortening lemma in [complete.md](complete.md), since the restrictions are one reduced big and one formal chunk equation. The second is direct. Choose the same r spanning digit columns in every chunk before restricting, then pivot after restriction. At most 8r pivots can be top digits. As in [cover.md](cover.md), a word having n lower pivots and a top pivot costs at least 3n+2 bits on the complete 32-bit grid. Without the top pivot and n≥1 it costs at least 3n−log₂(5/4)≥8n/3. Thus save at least floor((8R−16r)/3) bits. These counts first assign nonpivots, allowing five top values. They do not assume conditional uniformity of the remaining digits.

There are at most 4q^(2r−1) projective functionals at rank r by [tile.md](../rank/tile.md), also by the trivial count at full rank. The minimum saving after 32(2r−1) bits is 173. Summing with the factor four and grid density below two gives the claimed price on the original uniform t. Once the rank holds, affine counting proves the uniformity assertion. Equivalently one may integrate the 255 nonzero-possible upper words and all 256 reduced words independently. This observation is earlier than A, compression, masks selected at L1 and later measurements. In particular none of these is imposed to obtain the uniform law.

## Candidate arrays

Use each of the 4096 prospective L1 tuples in turn at the actual independent L1 point. Row r uses the sixteen cells at offsets 48c−1024r+i, 0≤i<16, for each indicated column c of X₁.

| r | c | number of predecessor rows |
|---|---|---:|
| 6 | 129 through 140 except 137 | 22 |
| 7 | 150 through 166 except 158 | 21 |
| 8 | 174 through 188 | 20 |

These are whole low response planes. If the projected row is in the predecessor span, at most the indicated number of determining cells specify its array on these positions. Each cell has at most 2⁵¹² possible values since it is packed from 128 radix-16 digits. Projection onto either sign determines the entire short cell by the paired coefficient argument of [grouped.md](grouped.md). For each fixed predecessor array this therefore costs at most 512 bits per predecessor. The determining cells can be chosen from the predecessor array alone.

None of the positions uses the opening of X₁ row 109 in X₂ row 15, which would be at offsets [416,448). Other opening inputs and earlier raw multipliers needed up through X₂ row 22 use only t, the fixed input and proposals, the L1 point and the first 256 setup positions. For each c, given t and the other X₁ rows, the array recovers the entire X₁ slot in row 109. Indeed unpack and subtract the other contributions modulo 16. The mask on row 109 is invertible modulo 16 by odd support, since modulo two the only irreducible factor of X²⁰⁴⁸+1 is X+1. All letters in the slot are short digits or negative bits. This argument uses the actual [Stock.foldParts](../StockFold.lean) and [Stock.pack](../StockSource.lean).

## Row 6

Hold t, the prefix [0,256) and W. These determine the root outer products and compression. The only varying X₁ slots are those touched by the actual first quotient, at columns 129 through 140. No predecessor response on the tested positions uses any of these columns. In the quotient the term with the reduced t is fixed, so by the second test the largest quotient atom costs at least 551 field words. Its digits all occur in the chosen slots except at most 2048 radix-eight digits in column 137. Hence the probability of dependence on a sign is bounded by

    2^(22·512+2048·3) / q^551 < 2⁻²²⁰.

This uses the quotient at its actual value. No independence after L1 passage is needed.

## Row 7

Hold t, the prefix and formal D₀. Use the full B₀ comparison. The upper B₀ expansion ends at column 151+3/8. Its last 2816 digits, starting at 150, give every word of one common upper product. Negative bits of the reduction start at column 152+3/4. The selected columns recover at least thirteen bit planes for every reduced word, including repetitions within each plane. Hold all unselected bits for the count, by enumeration rather than conditioning.

On the tested positions the remaining responses other than 8 and 9 use no varying suffix. Response 8 uses columns 171 through 187, so it sees only disjoint bits and D₀ data. Response 9 starts here at column 192. Its first such slot can see 256 bits of the second B₀ compression, which ends at 192+1/8. List those bits at cost 256. All remaining second H bits are fixed from D₀ and the prefix. These checks use the entire source slot even for a partial output, since the response convolves across it. Counting the free upper and reduced field words gives a bound on each sign of

    2^(21·512+256+(32−13)·256) / q^511 < 2⁻⁴⁴⁰.

## Row 8

On the earlier marginal use t and the prefix. After the formal B₀ comparison the reduced D₀ is uniform by the third test. Its upper words can be forgotten because neither the predecessor arrays nor this test uses them. Column 174 begins within the repeated negative bits of B₀. Through 184+3/4 there are at least eleven bits of each reduced word. All 8192 negative D₀ bits follow through 188+3/4. The remaining quarter of column 188 is part of the first B₀ compression upper product, determined by the prefix and the B₀ reduction. No additional randomness is needed from this quarter. Response 9 here uses columns at least 195, beyond the end of compression. Earlier responses other than 6 and 7 see no varying data. Thus the price per sign is

    2^(20·512+(32−11)·256) / q^512 < 2⁻⁷⁶⁰.

## From intrinsic to high products

On the actual setup fix the prefix and all true earlier readings. Changes of one high band lift by the first test. W preserves both root outer products and the prefix preserves compression. Thus X₂ stays fixed. On each small sign separately apply the intrinsic increments to vary the products of rows 8,7,6 through the other products below row 23. The later rows 23 through 29 admit their own corrections through all these readings by high42.md. These image additions prove the joint assertion. All failure prices used earlier marginals and a union over proposals. No later selection factor was charged.

Here is an alternative for **row 6 alone** with high42.md when the first test fails. Require t onto at fixed W on L and A of scalar rank k≥990 on the kernel of W,t on L. On a high band restore W,t and impose at most 2047−k remaining scalar equations. The second test has rank at least k. On one small sign, for a fixed nonzero target functional the projected array must lie in the K-span of the 22 predecessors plus a scalar space of dimension at most 2047−k, where K is the degree-64 sign field. This follows by transposing on setup directions on that sign and inverting its multiplication pairing with the functional. The extra equations depend only on the input and returned root proposal. Choose at most 22 pivot cells for the K-span. After fixing their values the remaining affine space has scalar dimension at most 2047−k by injectivity on that span. In the coefficient basis of K each projected coefficient has fewer than 33² possibilities by the size of the packed entries. Thus even allowing q⁶⁴ functionals the row-6 bound becomes

    2^(2048+22·512+11(2047−k)+2048·3) / q^k < 2⁻²²⁰.

Here the test uses only the chosen cells in a band. The signs are varied separately and the price includes the six bands. As in the main claim this yields the extra six high products through all other T₂ readings.
