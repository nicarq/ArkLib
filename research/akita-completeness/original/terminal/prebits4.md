# Earlier-source tests from Z₂ and O₂ only

This is an alternative to all4.md using the same setup, endpoint and admission tests. Replace the definition of A by freezing only Z₂ and O₂, the first 3312 packed cells of X₃. Use logical mean −1/2 for **both** the 2400 T₂ cells and the next 192 binary cells, followed by zeros. The sign here follows Stock.negBits, which maps x to the negatives of the 32 bits of (−x mod p). After embedding all 768 words in the independent 32-bit grid, every such logical entry is uniform on {0,−1}. Use the same four Z_h(T) limits on this earlier matrix. With these substitutions the bound in all4.md is exp(−96.25)+2⁻¹⁶².

Indeed follow all4.md through the three Hölder powers at fixed prospective masks and binary cells. The opening comparison is uniform in the binary translations. Its remaining input tests use Z₂ alone. The sole dependence on the binary entries in the resulting exponential majorant is
    exp(t ‖A_S ε + Nξ‖²),
where ξ consists of centered independent fair half-signs, and N concatenates their maps to the weighted raw response. They occupy row 11 and distinct columns 80–271, so N has block operator norm squared at most 4·31², and tr(NNᵀ)=192·12152 by the same calculation as e4.md. The setup ranks and grid densities were already paid. No binary rank predicate remains in this integral.

The same Gaussian linearization as for W, using subgaussian parameter 1/4 and −log(1−x)≤x/(1−x), bounds the average by
    exp(t c ‖A_S ε‖² + t c ·192·12152/4),  c=1/(1−2t·31²).
Thus relative to the table of all4.md add t((c−1)·603000000 + c·192·12152/4) to the log cost and replace t/T by tc/T. The checker verifies tc/T≤1 in every row. The same proof covers the same support classes, including the excluded medium event. No independence of the actual binary cells from T₂ prior to rank comparison is asserted.

Run python3 -B prebits4.py with the all4.py dependencies for the exact numerical implication. For the separate floating diagnostic of ambient4.md use
    bash matrix4.sh 3312 "$RUNS"/iid*-{1,fresh}/L3_n0_input.i8 > prebits4.log
which reads only the first 3312·128 bytes in each file and synthesizes the remaining means. The same pair of programs can use the complete input with argument 5904. The diagnostic has no information about T₂, the binary suffix or the selected mask.
