# Three omitted internal packets per interior opening row

Use interpolation.md with all 30 rows, omitting up to three whole internal packets per row or any parts thereof. Allow an additional r≤39 scalar rank deficiency through the omitted data. Keep the same comparison and 4500 criterion with the following prices. Run threeomit.py after the previous checks.

For L reduce the point cutoff to 2^16. When deleting a residual leaf of digit index j, use the price −log₂(1−c_j/2) in place of .098 by the same recurrence. For one complete internal packet each digit index 0,…,7 occurs in the seven retained residues modulo eight exactly seven times among its 88 chunks. This costs at most .665 per scalar word averaged over the entire packet. For an arbitrary single word one index among 0,…,7 is always absent, so use .675. The exact check charges all partial boundary groups together at most 30·158 bits by enumerating the chunks in them with local residue below seven. The result is

    L ≤ 30(2048 + 112·16 + 158 + .665·6144) + .675(30·4096+2r).

For M let u_i=β+1−v b_i/N and set p_i=min(128,log₂(1+2^u_i)). Now take M to be the maximum of Σ_i p_i over Boolean patterns. On indices with p_i<128,

    E[2^(−p_i) Z_i] ≤ density·(Q−1) 2^(−β) (1−2^(−p_i)).

Use Markov on the sum of these terms with threshold the sum of 1−2^(−p_i), skipping the test if the set is empty. Add the deterministic terms at p_i=128. Thus the normalized sum of 1+Z_i is at most the number of indices outside the same exception as in interpolation.md, and the chosen M works by geometric mean. This removes 128h extra bits.

Before H,P,Q' at most 496 positions per index are lost to the three packets and the two boundaries. If a further x positions are removed, use p_i≤.001+.130x. Indeed the check bounds u_i by −20 at x=0 and 127.5 at x=128/.130. Use convexity of log₂(1+2^u) up to this last x, then the cap. Consequently

    M ≤ 128·30·.001 + 1.170(30·4096+2r).

The margin at r=39 is 4513.85. The total point cost is below .41·2⁻¹⁴⁶ using 2^(−1/2)<.71 on the two half-bit roundings in openingband.md. The earlier half-grid and variation charges still fit. This extension concerns actual full images without simultaneous independence across bands.
