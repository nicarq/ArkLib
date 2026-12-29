# Sparse X₂ and rank-deficient isolated image cells

This is an alternative joint L4 bound on the original selected law for every fixed request. Work at the actual pre-T₂ observation of ../images.md, with the selected L2 response and opening fixed. No rank tests at earlier or later stages, assumptions on the binary suffix, correction tests or L3 minimum admission are needed. There is a rank expense on the isolated projection itself. A failed inequality does not imply an abort. In particular this is not a proof for all histories. Run python3 -B isolated4.py with the other terminal modules.

## Geometry

Use Stock.images, Stock.openingTrace, Stock.foldParts, Stock.next and Stock.pack of ../StockSource.lean and ../StockFold.lean. Index X₃ by 12 rows of 512 physical cells of length 128. An active X₂ row r contributes at most 8 opening cells starting at cell 3072+8r, and 80 T₂ cells starting at 3312+80r. An inactive row contributes zeros to both. For the first 3072 cells use the actual Z₂ digits. The 192 binary cells are in row 11 and columns 80 through 271. The other suffix cells are zero.

Choose upper bounds and disjoint sets of columns from this leaf, uniformly over all later readings. Let h bound the number of active X₃ rows. Let b columns be binary-only, permitting zeros. Select n isolated columns, each with just a single potentially nonzero T₂ cell and nothing else. The isolated cells must together be complete groups of eight planes of some T₂ output polynomials. The projection onto these 16n field coordinates has rank 16n−d on the remaining setup kernel. Take m other arbitrary columns, leaving all uncounted columns zero. All choices precede observing T₂ or prospective L3 masks.

Under the inequality

    41664 + 9·344960 h + 114688 m + 58240 b + 35730 n + 126250 + 27750 d < 25033103

the joint probability of reaching X₄ with E₄≥25033103 on such leaves is below exp(−92). One predetermined valid selection per leaf suffices. In particular one can search for an admissible selection by a fixed rule using this leaf only. When n=0 delete the constant 126250 for a deterministic implication.

For example, take X₂ supported on just row 1 or just row 2, with the nonzero Z₂ cells in one X₃ row and at most three such cells. Their columns lie outside the 80 T₂ columns, or the latter set would have to be shortened. The opening lies in row 6 at columns 8…15 or 16…23. The images are also in row 6, at 320…399 or 400…479. Thus h=3, b≤192, m≤11, n=80 works with d≤8 out of 1280, giving 25005882. This illustrates the test, without asserting that the specified leaf occurs with any particular probability.

## Deterministic part

The X₄ suffix costs at most 41664 as in e4.md. Each active X₃ row gives at most nine output polynomials for images and opening combined, each of energy at most 224(6·16²+4)=344960. Inactive rows give zeros. On any passing mask, every response column costs at most 2·224·16²=114688. In binary-only columns the physical coefficients are at most two in absolute value. There is only one active row in each such column, so the raw integer is at most 62 in magnitude, and the radix-32 high digit is at most two. This gives 224(16²+4)=58240.

## Isolated integral

Take a union over all 4096 prospective L3 mask tuples, and fix any one tuple independently of the setup fiber. For isolated columns bound only the sum of their response energies. This uses neither the compression nor the remaining T₂ outputs, which can be arbitrarily dependent on this projection. The selected projection is uniform on an affine space of codimension d, by the observation argument of ../images.md. Extending to the full 32-bit grid costs at most (2³²−99)^d (2³²/(2³²−99))^(16n). Thus each logical donor vector has independent entries uniform on −8,…,7 and these vectors are independent across columns under the comparison. No conditional uniformity after a mask or energy test is used.

In one column write z=CPx with C the negacyclic convolution of its single mask, P the packing, and x the logical donor. Use weights w of 1 and 2 as in e4.md. Write r for the low balanced residue modulo 32. On a pass the high digit is (z−r)/32. The squared weighted energy is bounded by

    (1+17/1024) ‖r‖²_w + (17/16)/1024 ‖z‖²_w.

This bound on unrestricted integers allows dropping the pass indicator. Use tilt s=.0008 and Hölder weights a=.7 and 1−a on the two terms.

The map C is invertible modulo 16 since the mask has odd weight and X¹²⁸+1=(X+1)¹²⁸ modulo 2. The image of P contains all even vectors by the singleton and pair structure. Hence z modulo 16 given its vector of parities is a product of uniform residues with those parities. At residue i∈[0,16) the maximum r² is max(i,16−i)². Put v=s(1+17/1024)/a. Thus the low log cost is less than 40.04 by the product of 32 one-site maxima over parity at v and 96 at 2v, with the parity fixed before averaging. No independence of parity bits is needed.

The centered x has subgaussian proxy 85/4 from the four independent signs at scales 1/2,1,2,4. The squared operator norm of √w CP is at most 4·31². Its squared Frobenius norm is 12152: PPᵀ is diagonal with singleton weights one on two aligned length-16 intervals, and weight two elsewhere. Each signed shift gives weighted squared sum 224·7/4=392, and there are 31 shifts with disjoint sites in the convolution matrix. The squared norm of √w CP applied to the mean is bounded by 2·31²·56. With p=s(17/16)/(1024(1−a)) and r₀=2p(85/4)4·31²<1, Gaussian linearization as in e4.md costs at most

    p[(85/4)12152+2·31²·56]/(1−r₀) < 1.85

in the log. The two contributions combine to less than s·35730. The comparison and all proposals cost less than 9+22.2d in the log since 16n≤38400. Markov with s(126250+27750d)=101+22.2d proves the claim. The conditional bound on every eligible leaf integrates against its original subprobability with no extra factor.
