# A second setup with unchanged middle law

Use exactly the native input, ordinary query, L1 point, root and L1 proposals in reach.md. Change only the following coordinates of the common setup. Its original single value one at index 1536·2048 stays. Write h=7·(16⁸−1)/15=2004318071, and a=1360072940, so −8a=h mod q.

For every listed pair (p,n) use a at 2048p and q−a at 2048n. First take (p,p+66) for p=45,46,47. Next take n=1409,…,1426 in order with respective p

    259,258,257, 323,322,321, 387,386,388,
    454,450,449, 515,514,513, 579,578,577.

In every pair both native slots have the same pattern (−4,−4). They agree coefficientwise in each native block, so all T₀ products remain δ modulo q. Their root response slots agree too. Hence the A quotient is unchanged modulo q by StockFold.lean, aQuotient. The T₀ digits are exactly as before. The root outer product reads them in chunks of 256, where the only nonzero chunks in each slice have index divisible by 88. Each changed position has chunk index 8p or 8n outside [0,11264) or indivisible by 88. The D product still has zero input. This preserves the complete X₁.

Only the first three pairs lie in the first 256 big slots used for L1 images. In each such pair the X₁ slots in every row coincide. For early rows this follows from the period six and the truncations in v. For late rows it follows from period eleven and both positions lying between 30 and 117. Thus all T₁ products still vanish modulo q. The L1 response also agrees at both positions, so A₁ remains zero modulo q. All L1 openings are unchanged and zero. The B and D products and compression have zero input, giving exactly the same X₂.

At L2 image number 10t+b the changed positions are scalar taps on cells 16(p mod 64) of row t with p div 64=b, likewise for n. The table of X₂ in reach.md gives a constant length-128 polynomial, whose common coefficient modulo q is

* zero for b∈{2,3} or t≥12,
* s h for t<9 and s h/4 for 9≤t<12 otherwise, where s=−1 for b=1 and s=1 for the other b.

Each corresponding digit plane has energy 224 times its common digit squared by Stock.pack. The checker visits every modified cell in the actual buffer, reduces in the specified representative range, scatters the 2,400 digit energies, and calls the original spectralbase.base with the same opening treatment as reach.md. The result is

    B = 3792905183 / 20480000000 = .185200448388671875.

All conditional lower bounds in reach.md still hold, including R>1441 with P_low≤.00230992 and the larger unsplit-price event. The final direct .399 upper bound in reach.md used zero T₂ products and is specific to the first setup.

Moreover this second prefix is outside the general rate test displayed in fallback.md. Write Iⱼ for the physical sum of image energies alone. Even setting high, binary and opening allowances to zero and evaluating every maximum at l=9632 forces a price of at least

    Σⱼ U(Iⱼ+28672+9632)/512 = 26941553359 / 25600000000 = 1.0524044280859375.

The penalty is zero there for every nonnegative rate. This comparison also applies if restricting the individual digits by the final arithmetic-progression caps in fallback.md. Every cell has g=4 and residue 2, permits low squared values 4 and 36, and admits middle squared value 64 within its absolute bound. The value 9632 equals 2·224·4+245·32, with 245 attainable as a subset of the two cells' weights alone.

This is a limitation of those sufficient tests. It does not estimate true rejection from below or prove an obstruction to setup averaging. The same X₂ occurs on two exceptionally rare prefixes, and the opening-independent conditional middle statistic is exactly the same in both.

Select `joint_response` in [replay.py](../replay.py) to check [the second setup](imagecase.py) with the same input to [tilegram](tilegram.md).
