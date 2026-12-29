# Three response rows on the high bands for every repeated block

Fix one arbitrary nonzero legal native block repeated at all 1024 positions, any query and any returned root proposal. Outside joint exceptional mass below **2⁻²²³** the eighteen products T₂ on rows 0,1,2 and bands 4 through 9 are jointly uniform through the first 256 big setup positions, every earlier reading through X₂, the selected response and opening and the four low T₂ bands. The other high products are not held. In particular this keeps the earlier X₃ rows before row 6 and all its non-image cells. There is no setup or input rank test. Run [firstthree.py](firstthree.py).

## The eleven source values

Use [rowphase.md](rowphase.md) on columns c below 128. For a prospective tuple the repeated contribution to the L1 raw response is a cyclic map on the eleven digit slots d of the uniform common native reading t. The remaining contributions are fixed, independent of t, since X₁ row 109 in these columns is still in the repeated part. The cyclic output repeats every eleven columns. The nonconstant Fourier modes are invertible except on prospective probability at most 40·2⁻⁶⁴⁵ by rowphase.md. We also need the constant mode.

On either big sign, vanishing of the sum of the 44 expanded masks implies that the entire sum vanishes by short injectivity. Each coefficient has magnitude at most 44. Compare each colex support to a uniform 31-subset of 128 positions, at cost binom(128,31)/2⁹⁸, retaining independent signs. Given the 44 supports, the probability of any prescribed sum is at most the product of b(n)=binom(n,floor(n/2))/2ⁿ over the 128 occupation counts n.

In this expectation one may replace the 44 subsets by independent Bernoulli entries of parameter p=31/128 for an upper bound. Hold every other row and use that b is decreasing. The factor at a position is its value with that position included, plus a nonnegative multiple of its omission indicator. Expand the product. Any k specified omissions have probability at most (1−p)ᵏ by sampling without replacement. Iterate over rows. Hence the missing constant mode costs at most

    (binom(128,31)/2⁹⁸)⁴⁴ · (Σ_i binom(44,i)pⁱ(1−p)^(44−i)b(i))¹²⁸ < 2⁻²³⁶.

On good masks the eleven raw responses on any eleven consecutive such columns determine all d over the big ring by cyclic inversion, and hence determine t. This does not treat these responses as independent uniform polynomials.

## Actual setup directions

As in [high42.md](high42.md) take one high band. Preserve W by an opposite change for each slot at a fixed exterior slot in [640,1408) with the same residue. Impose a full formal product on this section, using Z₀ as multiplier. Its reduction is the aggregate expanded root mask times t. The aggregate is a unit or zero by shortness, since every coefficient has magnitude at most 2048. In the zero case impose the formal product with the native row instead, since Z₀ vanishes. In either case t and the actual root quotient are preserved, and the section preserves every earlier reading. Its equations are independent of t and all subsequent masks.

Let E be the scalar row span of this formal map on the band, of dimension at most 4095. A failed joint projection gives a nonzero tuple of scalar duals of the three products whose setup pullback belongs to E. Use ordinary signs of degree 64. The part of E supported on a single sign has dimension at most 2047. Indeed, on each pure sign the setup cells are multiples of the opposite factor X⁶⁴±ι by arbitrary polynomials of degree below 64. The correction preserves that form. The formal images on the two pure signs are therefore the same vector space multiplied by the respective factors, so have equal dimension. Their sum has dimension dim E, proving the bound by restricting E to the opposite sign. This is a statement about the full formal output before reduction.

## Triangular digit counting

At a local big position j in a band the sixteen ordinary cells of row r are the digit plane numbered (64r+j) mod 3 of column floor((64r+j)/3), packed cellwise. We count on admitted paths for a proposed L1 tuple. The three balanced radix-16 planes then recover the actual integer response, by [Stock.admits](../StockSampler.lean).

Use a consecutive list of rows starting with r₀ and ending at most at 2. Take c₀=22r₀. For a=0,…,10 and i=0,1,2 in this order, take

    j=3(c₀+a)+i−64r₀.

The leading row uses digit i at column c₀+a. At relative row u the column is c₀+a+21u+floor((i+u)/3), the digit (i+u) mod 3, hence the phase relative to c₀ is a−u+floor((i+u)/3). For u>0 it is an earlier phase or the current phase at an earlier digit. Two columns in the same phase differ by a fixed integer array. Indeed their repeated contributions agree over the integers. Thus through a given digit their radix-16 representations determine each other by modular addition, including carries. This uses [Stock.response](../StockSource.lean) and the actual low-plane ordering.

For the negative starting indices in the two-row case, list the middle and high planes of column c₀+21. With three rows add the high plane of c₀+42 and the low plane of c₀+43. These four planes suffice. The columns c₀+21 and c₀+43 agree up to a fixed offset. From the low plane of the latter recover the former low plane, so both entire columns are known. Column c₀+42 is used only in its high plane. Each listed plane costs at most 4·2048 bits.

For fixed duals project the pullback in E onto the tested sign or signs and onto the visited cells, in order. Suppose the leading dual is nonzero on each tested sign. At each cell all other terms on those signs are already known. Multiplication paired with the leading dual identifies the projected packed digit cell invertibly. On one sign this determines the entire short cell by [grouped.md](grouped.md). Given previous pullback values the possible current values lie in an affine space of dimension e equal to the current increment of the projected row-space dimension. On one sign every determining coefficient after inverting the pairing has at most 31² choices, since packed coefficients have at most 31 consecutive values and projection pairs them. This costs at most 10e bits. On two signs invert packing entirely, costing 4e bits. The previous array is known inductively from the previous pullbacks and boundary lists. Thus one may multiply these branching bounds even though the offsets change with earlier choices. The increments sum to at most the projected row-space dimension. After the eleven phases, each surviving branch specifies at most one t.

## Cases and price

* If the dual of row 0 is active on both signs, use the full three-row recurrence. Pay six sign duals, four boundary planes and 4·4095 bits.
* If some active sign omits row 0, project just to that sign. Use one or two consecutive rows among 1,2 starting at the first nonzero one there. The other sign can be ignored. Pay two sign duals, two boundary planes and 10·4095 bits. No enumeration of ignored duals is necessary.
* Otherwise, unless the first case applied, all duals live on the same single sign, with row 0 active. Use the three-row recurrence and the pure part of E. Pay three sign duals, four boundary planes and 10·2047 bits.

Each sign dual costs at most 2048 bits. In every case the total is below log₂(q²⁰⁴⁸)−4000, so the original uniform t pays the bound without conditioning on any other reading. Union over bands, cases and the 4096 prospective tuples including the Fourier exceptions. The affine directions per band preserve every other band. This proves the simultaneous assertion on the actual good leaves.
