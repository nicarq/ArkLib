# Joint grid for all low Z₁ planes

This is a marginal law in the original honest stock experiment. Assume the weak root lift of ../universal/suffix.md at any passing root proposal. Use all Z₁ low planes with column c outside [129,141). With the stronger lift as in center.md one may use **all 256 planes jointly**, i.e. 524288 logical low digits. On the independent centered T₀ grid, conditional on the information specified below, their joint probability mass function everywhere lies between

    (1−5·10⁻⁹) 16^(−N)   and   (1+5·10⁻⁹) 16^(−N),

where N is the number of digits used. The joint product comparison applies before L1 passage. In the reached experiment only the upper comparison is needed. Its density including the root grid and L1 selection is at most 1.05·1.01·1.000000005. The excluded mass is the root B₀ comparison exception and an additional L1 mask exception <2⁻¹⁶⁷. Run lowgrid.py.

## Observations

Use the root B₀ comparison and prospective L1 masks in center.md, with no tap-count screen. Retain the input and fixed ordinary query, passing root mask, fresh L1 point, prospective L1 masks, setup prefix through big slot 255, D₀ and substituted B₀. This also fixes the products T₁[0:65], since their source rows are fixed. Under the strong lift retain the actual A₀ quotient too. The retained data are independent of T₀ before further rank and passage tests. On the weak lift omit the indicated columns so the A₀ quotient does not enter them. Extend T₀ to independent centered grid words at cost less than 1.05, and drop any earlier good indicators involving these grid words. Do not condition on Z₁ middle or high digits, later openings or suffix cells depending on T₀. In particular the claimed grid does not allow those cells to be fixed in a later calculation.

A logical low digit of the unrestricted raw response is just its value modulo 16 with a fixed relabeling. On passing, this agrees with Stock.decompose since the admitted interval is representable. Work with the raw residues. Separate each big column into the 16 residue classes of output positions modulo 16. A class has 128 positions. By Stock.expanded and Stock.response the multiplier on X₁ row b is the negacyclic L1 mask on each such class. In a character of the entire output, at each used column and class write v for its vector of 128 frequencies modulo 16. The input frequencies from that class are C_bᵀv for the corresponding negacyclic mask matrix. This matrix is invertible modulo 16: modulo two the ring is the quotient by (1+X)^128 and the mask weight 31 is odd. Hence the determinant is odd.

## One T₀ word

Write a=.76, b=.91. Each T₀ grid word supplies ten independent low letters in [−4,3] and a uniform top in [−2,1] translated by the sign flag of the lower block, equal to one if the lower block is negative. This follows directly from the centered grid and the balanced expansion. For arbitrary character frequencies modulo 16 on these eleven letters the characteristic has modulus at most

    a^(number of nonzero low frequencies) b^(indicator of nonzero top frequency).

Here is the recurrence checked by word(). Put ζ=exp(2πi/16), h the top frequency, d the absolute characteristic of its untranslated uniform four-choice letter, and B=b if h is nonzero, otherwise 1. Let Aₖ=a for nonzero k, otherwise 1. For each low frequency k put

    Tₖₕ = (1/8) Σ_{x∈[−4,3], x≠0} ζ^(kx+h·1{x<0}).

The check gives d≤B, the ordinary eight-letter characteristic at k has modulus ≤Aₖ, and d|Tₖₕ|+B/8≤AₖB. Apply induction on the number of low letters. If the highest is nonzero it determines the sign, and the ordinary lower characteristics multiply. If it is zero use the induction hypothesis at the same h. This proves the recurrence including any missing coordinates modeled by zero frequencies.

## A simultaneous binary distance estimate

Use only X₁ rows 66 through 108, 43 rows. They lie entirely in T₀. In each class of 128 positions the slot has eight consecutive 256-word planes starting at 8(256b+c−16768) modulo 11. Thus at most 16 of the 128 positions are top letters. For each binary v≠0 require that the sum of Hamming weights of C_bᵀv on non-top positions over those 43 rows be at least 260. The deleted positions depend only on c modulo 11 and b, and are identical for all 16 classes.

To verify this test in probability, let r be the dimension of the cyclic span of v over the binary field. In the ring with modulus (1+X)^128 such vectors have multiplicity 128−r at 1, so there are at most 2^r of rank r. The vector and every image has period dividing n, the smallest power of two at least r, because 1+X^n=(1+X)^n annihilates them. For r≤16 each nonzero image repeats on every consecutive interval of length 16. All images are nonzero, so at least 43·7=301 positions survive.

For r>16, temporarily replace each support by independent Bernoulli bits of parameter p=31/128. The prefix law is dominated at cost ρ=1/(2⁹⁸ p^31(1−p)^97) per row since the admitted support probabilities are all equal. The image at v depends on n independent parity bits of parameter u=(1−(1−2p)^(128/n))/2, obtained by grouping mask sites modulo n. Its 128 output coordinates are linear forms in these bits. Any r consecutive forms are independent as linear forms: before grouping they are consecutive cyclic shifts of a reversal or shift of v, and any initial dependence of length ≤r would constrain all shifts to a strictly smaller span. Grouping equal columns leaves the row rank unchanged.

For a consecutive window of r positions let m be the number of non-top positions in it, W the weight on them. At radius 8 we have

    E 8^(−W) ≤ (1−u+u/8)^m.

Indeed condition on all but m input parity pivots. The remaining affine map is a permutation. Pairing its probabilities in decreasing order with 8^(−W) gives the maximum by rearrangement. Since u≤1/2 the identity permutation already gives that ordering.

For one row let Y be total non-top weight. Across 128 cyclic windows, the weights sum to rY and the average m is at least 7r/8. Hölder on the 128 factors 8^(−W/128) gives E 8^(−rY/128)≤(1−u+u/8)^(7r/8). Multiply over rows and restore the support law. The joint price at one rank and one phase after a union over v is at most

    2^r 8^(260r/128) ρ^43 (1−u+u/8)^(43·7r/8) < 2^(−178).

Taking 112 ranks, eleven phases and the 1.01 stopped L1 cost gives the asserted exception. This test uses only masks, so the sharper price at the original support law does not use any setup density.

## Summing the characters

Every nonzero vector v over the residues has a nonzero binary leading layer obtained by division by the common power of two and reduction modulo two. Its binary image weight counts a subset of the nonzero residue entries. By the distance estimate, the character bound for this class and column therefore spends at least 260 low factors a. Use half the exponent of each low factor for that estimate.

The word bound factors over individual letters, even when a word supplies several different columns or classes. Letters outside the 43 rows can be discarded at cost one. With the remaining half of each low exponent and the entire top exponent, sum over the 128-dimensional v in this class by Hölder across the 43 masks. For each mask its transpose permutes all vectors modulo 16, so after raising to power 43 the sum factors by position. Enlarging this last sum to include zero, the total contribution of nonzero v is bounded by

    s = a^130 (1+15 a^(43/2))^112 (1+15 b^43)^16 < 1.2·10^(−12).

The all-zero v contributes one. Hence the sum of absolute characteristics of all nonzero joint frequencies is at most (1+s)^4096−1≤4096s/(1−4096s)<5·10⁻⁹. Fourier inversion gives the result. This multiplication uses only the product upper bound after the one-word calculation. In particular it does not assume different column or class responses independent before proving the comparison.
