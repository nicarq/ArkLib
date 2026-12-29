# An early increment for all repeated blocks from the opening point

Fix any nonzero native block repeated at all 1024 positions and any ordinary query. On reaching X₂ the row 15 is outside the span of rows 0,…,9 on both degree-64 signs except on mass below **2⁻¹⁹⁰**. This is intrinsic, with no lift or F condition. In particular it includes layouts where the entire raw part of row 15 vanishes. Use [Stock.openingEarly](../StockSource.lean), [Stock.foldParts](../StockFold.lean), [repeated.md](repeated.md) and [opening15.py](opening15.py).

Let E be the point field of size Q=q⁴, K a degree-64 sign field. The extension basis of Stock.basis is 1 and ζʲ+ζ⁻ʲ for j=1,2,3 with ζ of order 16. The identity follows by multiplication and ζ⁴+ζ⁻⁴=0. The degree is four because the first positive power of q equal to ±1 modulo 16 has exponent four. The four embeddings σ:E→K give an invertible change of basis over K by separability.

## Recombine before testing the span

Fix the whole setup and L1 mask data before drawing the L1 point. All earlier ten X₂ rows are fixed. The L1 proposal choices depend only on X₁ and the masks. In row 15 use the 352 packed cells of openings of X₁ rows 96,…,106. For each opening a group of 256 words produces eight planes, each with two packed cells. Add corresponding cells with weights 16ʲ over the eight planes. This K-linear column map on the whole earlier span leaves four cells per opening. Since packing is linear on words, these are packed cells for the four original extension coordinates. On each opening change these four entries to the four embeddings by another K-linear column map.

Let dₐ, a modulo eleven, be the repeated T₀ digit slots of repeated.md. For each a,h let cₐₕ in K be the packed projection of the 128 entries dₐ[16j+h], j=0,…,127. Write uₕ for the multilinear weights of the four low point axes. Write Wᵣ for the sum of multilinear weights of the eight high point axes for column indices congruent to r modulo eleven. At embedding σ the output on opening b equals

    Σᵣ σ(Wᵣ) C_{a(b)+r,σ},   C_{a,σ}=Σₕ σ(uₕ)cₐₕ,
    a(b)=(256b−16768) mod 11.

This follows by expanding the definition of Stock.openingEarly. All eleven phases occur. Thus for each embedding the map from the eleven σ(Wᵣ) is a cyclic convolution up to permutation.

## All four convolutions are invertible

Price the exceptions on the prior T₀ and low-point marginal. T₀ is uniform in the big ring since the common native row has a unit. Fix the four low axes and choose any h with uₕ nonzero. For a given embedding and eleventh root ω, singularity at ω requires

    Σₐ ωᵃ C_{a,σ}=0.

Vary exactly the 128 digits of d₀[16j+h]. They are the low **eight** radix-eight planes on the sixteen words 16k+h for 0≤k<16 of the first 256-word chunk. All other digits held fixed, at most one choice works. Indeed the packed projection on a sign is injective on short cells by the sum-of-squares test on coefficient pairs, followed by inversion of packing. The varying coefficient σ(uₕ) is nonzero.

For each of the sixteen words the quotient after eight balanced digits has at most ceil(q/8⁸)+1 possible values on the centered representative interval. The upper three digits are determined by it. Count these choices before normalizing by q¹⁶. Summing over both signs, embeddings and frequencies gives at most

    88 ((ceil(q/8⁸)+1)/q)¹⁶ < 2⁻³⁷⁶.

No point-dependent selection of a T₀ marginal is needed because the low point is independent.

## Counting the remaining high points

Now fix the setup, masks and low axes outside that exception. Inverting the four convolutions maps the transformed earlier span to a K-subspace of dimension ≤10 in K⁴⁴. Failure requires the vector of the four embeddings of W to lie in it. Undo the embedding basis change to see an ordinary Fq⁴⁴ vector in a K-space of dimension ≤10. At most q¹⁰ such vectors are possible by choosing ten determining coordinates. This argument does not require the constraint to be E-linear.

View W as a polynomial modulo Y¹¹−1, the product of the eight factors (1−pᵢ)+pᵢY^(2ⁱ) of the high axes. Hold fixed the last four axes. Their factors are invertible because E has no nontrivial eleventh root, and the value at one is one. Hence there remain at most q¹⁰ possible folded vectors w from the first four axes.

With no Boolean coordinate among these four let tᵢ=pᵢ/(1−pᵢ). Each unfurled coefficient is a common factor times the product of tᵢ for its set bits. The residues 5 through 10 have only one term each. Thus

    t₀=w₇/w₆,  t₁=w₇/w₅,  1/t₃=w₀/w₈−t₀t₁,  t₂=t₃w₅/w₉.

All four axes are recovered uniquely. With exactly one Boolean coordinate fix its index and value. At least one edge in every remaining axis has both ends alone in their residues on that face. This finite check is in the companion script. The edge ratio recovers that axis. Two or more Boolean coordinates cost at most 24/Q² by a pair union. Including both signs and the singularity cost gives at most

    18 q¹⁰/Q⁴ + 24/Q² + 2⁻³⁷⁶.

We can save one further factor q in the first term because the coordinate sum of W is one. On any nonempty section the constant-coordinate functional of that sum is a nonzero Fq-linear functional, so at most q⁹ vectors occur. With this improvement the bound is below 2⁻¹⁹⁰.
