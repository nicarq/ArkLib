# Including the first endpoint in the pair estimate

Use both alternatives of nfixed.md, still on the weak root lift only, with the original L1 endpoint distribution. The bounds below apply under exactly its prospective L2 convention. Run nopen.py, nfixed.py, nhit.py and nprice.py. Use ../terminal on PYTHONPATH. Take h=1 for k in [0,32), [192,224), [240,256), [320,328), [352,416) or [432,448). Use h=2 on [416,432) and h=0 on the other 328 pairs. Each tabulated quantity is a lower bound in bits on the negative logarithm of the tail.

      N       h=0     h=1     h=2
     7000     4.85    3.73    2.86
    10000    16.20   13.65   11.61
    12000    25.87   22.27   19.38
    15000    42.89   37.88   33.63
    20000    73.79   68.01   62.56
    30000   139.02  132.51  126.29
    33000   158.73  152.32  145.97
    34000   161.48  158.73  152.57

After summing over k, the maximum at 10000, 12000, 15000, 33000 and 34000 has respectively 5.47, 13.97, 28.96, 141.79 and 148.31 bits of tail before selection. No tests are made on F or on the endpoint. The target rates near 7000 through 15000 are still larger than these estimates.

## Boundary openings

In addition to the 43 openings of nfixed.md, use the half-row argument of ../terminal/raw.md including its ordinary() check. Apply it to row 65 using its high T₀ half. Retain row 109 as an arbitrary cell in the deterministic charge. Its other half could be correlated via A₀ with any T₀ variation. Apply it also to ordinary rows, using either T₀ half whose highest column bit has nonzero interpolation weight. Omit the affected low and middle Z₁ cells and the row 109 part of the affected high as in nfixed.md before using this comparison. Thus changes to the true A₀ quotient are unrestricted. Where selected words meet a retained column at distance two it is only at digit 9 or 10, already fixed in the exposure. Indeed an eligible digit has ordinal at most 7, so preceding lower digits are at most seven 256-word planes away and any lower digit in [0,7] of the same word is at most seven planes away. All can touch only adjacent columns. The exposure, including the top, is fixed before the usable low letters are varied. Varying those letters in the raw half changes no used entry of any other row. In particular one does not need a fresh A₀ reading to perform the clean Z₁ comparison.

If the required highest column bit is lost by a Boolean endpoint, retain the opening among the arbitrary cells at its old h. Each k hits at most one such row, hence this event costs at most 1/Q, Q=q⁴. On it use nfixed.md on the clean exposure measure for the 43 interior rows. Those moment comparisons are uniform at every fixed endpoint once the good exposure indicator is imposed. In particular the 20000 row for old h=2 gives a cost below 2⁻⁴⁵ there before multiplying by 1/Q. For smaller thresholds simply pay 2⁻¹²⁶. Impose both exposure indicators before using exponential moments, dropping the irrelevant one in each branch. nhit.py verifies the half-row divergence and density charges. Their sum with the earlier 43-row, damping and complete.md exceptions and the large-threshold Boolean cost is below 2⁻¹⁶⁸. On the ordinary branch the count of independent raw, opening and low cells still fits 14. The h=2 case is unchanged from nfixed.md.

## Four early openings

Write x for the physical energy of E divided by 896. By Stock.pack this is an average of the 512 constituent squared logical digits with weights 1 or 2. Fix the L1 point. Given x≤b, we can use trace allowance 224·896b on E and the bound

    D(n) ≤ a = min(4·1432804,112·896b)

by conjugacy and Parseval. In the weighted frequency sum for w of nfixed.md use the upper bound

    4·112·896b/a + 63 exp(−a/(2c))

in place of five and a in place of L₀. This is the same chord estimate. One may use l+a for the upper bound of max(2S+D) instead. In bounds(k,b,h), k denotes the quantile index. The choice between bounds depends only on this index and the predetermined parameters. The determinant proof of nfixed.md then gives the upper mass p(b) in hexp on the good exposure measure for each endpoint where x≤b, before the common density. The floating logarithms in event only choose an integer Y. The bound uses directed Decimal arithmetic at that integer.

For the increasing grid ending at 64 take each pair of successive knots a,b, starting at zero. For any fixed z in 2,…,79 the function

    V(u)=max_{a,b} p(b)(z+u−a)/z

is positive, increasing, convex and above p(b) on the corresponding interval. Thus it majorizes the price at x everywhere. Now use Jensen on the 512 equally or doubly weighted digits. By Stock.openingEarly each relevant K element is a multilinear map of 12 uniform L1 endpoint coordinates with fixed coefficients in the prime subfield. If constant, its value is a vertex entry of X₁, of magnitude at most four, and all digits have square at most 16. Otherwise choose an axis with nonzero slope polynomial. This polynomial in the other variables has degree ≤11, hence vanishes on mass at most 11/Q by the polynomial zero bound. Away from zero slope the value is uniform on K after integrating the chosen axis. Thus the expected envelope per digit is bounded by the greater of V(16) and

    (2³²/q) Σ_{d=−8,…,7} V(d²)/16 + (12/Q) V(64).

This only uses marginal distributions, even if all those coordinates are identical. It integrates an upper function of the endpoint against the unrestricted endpoint law after the earlier good exposure comparison has been used. Choose z before observing the endpoint, multiply by 1.10 and add the stated errors. This gives the returned prices.
