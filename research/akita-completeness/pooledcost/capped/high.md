# A chord for high energy

Write U for the total high input energy of the column and A for a pre-setup upper bound on it. Let C = 28672. Use [the earlier high moment bounds](../coupled/cutoffs.md). The same high comparison as before implies that the integral of H over any prospective mask event of mass p is at most

    m(U) p + s(U) ψ(p)
    m(U) = 296 + 1286 U / 10^6
    s(U) = (189/155) (112 U / 100000 + 11).

Indeed the conditional second norm of the centered dominating term is at most s(U), and the fourth norm at most (1774/1000) s(U). Use R ≤ 8 U and the triangle inequality on the earlier second norm. For a common finite list of positive a, take ψ(p) to be the minimum of

    a p + (1−p)/(4a)
    a p + 27 (1774/1000)^4 / (256 a^3).

These are nonnegative, by inspection. The event inequalities follow from [EventPlanes.second and fourth](../pool/modules/EventPlanes.lean) by scaling. In this step the endpoint C is applied separately. The variable at interior U uses the same list as both endpoints.

At each endpoint u = 0 or A, take M and S to be the upper integer roundings of m(u), s(u). For the integral curve of the high energy at u use the minimum of the cap C p and M p + S ψ(p), with the lines rounded upwards as in [endpoints.py](endpoints.py). Increasing a negative slope to zero is safe. Any discarded line above the cap line is immaterial. Include a = (C−M)/S in the common list for every possible endpoint. Consequently

    M p + S ψ(p) ≤ C p + ε(u)
    ε(u) = 27 (1774 S / 1000)^4 / (256 (C−M)^3).

The clipped integral curve plus ε(u) dominates the unclipped expression. Since ψ≥0 and m and s are affine, the actual integral at U is bounded by the weighted sum of both endpoint curves plus their errors with weights 1−U/A and U/A. [EnergyChords.event](../pool/modules/EnergyChords.lean) checks this implication.

Align the two upper curves on the common auxiliary unit interval, with the same other energy envelopes at both endpoints. The resulting weighted integral is an upper integral for the actual high component on every event. The old hinge transfer with marked errors now adds the weighted sum of ε values times the maximal slope 14246000. Convexity of K or Q from [the endpoint argument](README.md#estimating-a-second-low-component) bounds the auxiliary price by the same weighted sum of its two endpoint prices. This interpolation precedes rounding and taking the separate maxima over image bins. For any nonnegative energy rate b, the larger of adjusted endpoint prices f(0) and f(A)−bA therefore suffices after adding bU on the actual prefix. [EnergyChords.affine_price](../pool/modules/EnergyChords.lean) checks this last step. The old comparison uses the actual raw mean upper bound on U, so its restrictions and all prior error estimates apply.

For A, count all 60 physical inputs in the high pair. Charge 14336 to each response cell, to each E1 or T1 cell on residue A of the old notation or row 109, and to each remaining quotient region. An inactive earlier row supplies zeros. Use 224 for bit cells and zero on padding at the end. Round that sum up to one of 360000, 470000, 600000, 760000 or 860160. The set of row residues is known before setup. No earlier coefficient-tail exception is needed.

[endpoint.cpp](endpoint.cpp) interpolates the endpoint guides on the original 50-unit grid with 128-bit accumulation. It takes the maximum after subtracting the second low rate at the upper endpoint where required. The result is convex in the image allowance before rounding, so the chord over bins of width 64 applies to each integer. The [checks](verify_prices.log) include direct comparisons at all integer values for 24 representative choices.
