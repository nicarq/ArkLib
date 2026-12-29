# The opening of row 9

Add row 9 to op.md at cost below **0.000017**, for any h. Run python3 -B nine.py. Use vlaw.md and charge both of its exceptions. Extend the 63 uniform upper words of the second compression to the centered 32-bit grid at density η⁶³. The 64th word is zero.

The eleven radix-eight planes of width 64 lie in X₁[109,194] at offsets [256,960), with all other entries of this slot zero. Use the low group at local group index 6 of X₂ row 9. Its higher-axis neighbor 4 is zero since c=193 is in the zero H branch. At cell 0 in the group use the four low axes and this axis to zero. The five columns can be replaced by the five vertex columns at 0,1,2,4,8. Singularity over K implies singularity over the fraction field by op.md.

Write x for the integral basis generator in star.md. Here (x⁴)=(2) since x⁴=2(2x²−1) with the second factor a unit, its conjugate values 3±2√2 having product one. A primitive normal vector exists on failure. Count it up to units modulo x⁸, i.e. modulo 4, with (15/8)4¹² possibilities. Each class lifts to 2⁹ projective classes modulo x¹¹ by normalizing a fixed unit coordinate. We use the same leading vector w over F₂ throughout, nonzero of length four.

## Projected mask ranks

Each of the four basis coordinates uses a distinct stride residue. In each such residue the input positions are 16+i, i in I={0,…,43}, except that residue 15 only uses J={i∈I : i mod 4≠3}. Indeed position i=4d+j reads plane d of word 16j plus the residue. As in op.md the output shifts are 8a+e+2b for vertex a in {0,1,2,4,8}, lane b=0,…,3, e=floor(k/4).

Given w and input indices S⊂I, let δ(S) be five minus the binary rank of the five output rows projected by w. The checker upper-bounds Pr(δ(S)≥d) by P(S,d) as follows. Enumerate all dimension-d binary subspaces of relations on five vertices by reduced echelon bases. For a basis vector r write R=Σₐrₐ X^(8a). Vanishing on S imposes linear equations on the mask bits given, up to a common cyclic shift, by

    X^(43−i) R Σ_b w_b X^(2b),     i∈S.

Products have degree ≤113<128 so the common w factor can be dropped to compute rank. For rank t, pivot mask bits are specified by the others, admitting at most Σ_{j=0}^{31} binom(128−t,j) supports of weight 31. Divide by 2⁹⁸ and sum over the echelon bases. The rank is common to all residues of a block. Discard δ(I)≥2 for either parity and any w at cost ≤30P(I,2).

## The congruences

Given a primitive normal class, vanishing on the five vertices modulo 4 costs at most

    4^(−20) 2^(6d+2e'),   d=δ(I), e'=δ(J).

Indeed the input digits are independent uniform mod four. The top has four consecutive lifts given the ten low digits. At the response output taking the balanced low digit preserves residues. In the reduction mod two the basis becomes 1,x,x²,x³+x. Add the fourth input component to the second, an invertible change since its support is contained in the second's. The four diagonal blocks of the resulting triangular binary system are the five-row w tests, three on I and one on J. A binary rank lower bound gives the same number of independent mod-four constraints by an odd minor. For blocks missing no input take the indicated subsets by freezing extras.

Consider the twelve words of the first three basis residues. Suppose each has at least one nonzero digit among planes 6–9. Conditional on all digit residues mod four and the full higher digits 6–9, the high bits of digits 0–5 are then free. Indeed the top lift with any given residue depends only on the sign of the ten-digit balanced low sum on the centered grid, and this sign is fixed by the highest nonzero digit. Hold the fourth component fixed as well. Changing a free bit changes the input by ±4. Modulo x¹¹ the extra constraints after dividing by 4 are mod x³; response digit carries of size 16 disappear. The three basis components now contribute 1,x,x². Thus each lifted normal incurs at least 3(5−m) independent bits with m=δ([0,24)). Relative to the base price one can multiply by min(1,2^(3m−6)), including the 2⁹ lifts.

If one of the twelve words has all four tested digits zero, charge 8⁻⁴ per word and use just the base test. Remove these digit positions from the corresponding residue, leaving L=I minus {24+j,28+j,32+j,36+j} at that word's j. Restrict the fourth component to L∩J so the triangular change remains valid. The base factor 2^(6d+2e') becomes 2^(4d+2δ(L)+2δ(L∩J)).

In each sum over exact deficiencies use the minimum of their individual upper tails as an upper bound for the intersection. The union over normals multiplies the base 4^(−20) by (15/8)4¹². The bound is the same for each of the eight blocks and uses only the earlier marginal of the compression words and the independent prospective mask.
