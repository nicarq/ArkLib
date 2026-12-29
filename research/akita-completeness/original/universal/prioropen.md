# An extra row in the phase comparison

Use only the original weak-lift experiment of linearphase.md. In the phase comparison consider one fixed class j=floor(k/16) mod 3. The selected Z₁ rows use only the low digits on columns

    C = { (64r+h)/3 : 0≤r<12, r≠6, 0≤h<64, h≡j mod 3, r+j≡0 mod 3 }.

On this marginal, after the sign step of renyiphase.md, one may use O₁ at X₂ row 14, k≥64, as fresh grid cells. Keep the other 64 positions of row 14 while integrating this part. The extra rank-free cost for all three classes together is below 2⁻²⁰⁰, and the .07 density log allowance of renyiphase.md still suffices. There is no assertion of uniform openings at fixed full Z₁. Run [prioropen.py](prioropen.py) after [raw.py](../terminal/raw.py) and lowgrid.py.

Start with the prospective L1 comparison and B₀ substitution of [lowgrid.md](../terminal/lowgrid.md), prior to observing the low digits. On this marginal we only need T₀, the setup prefix through slot 255, the selected low Z₁ entries and row-14 openings. The entire A₀ quotient is omitted. It enters none of these positions. Use the full centered T₀ grid once. The initial 64 positions of row 14 are openings at X₁ rows 64 and 65. The rest are X₁ openings at rows 66 through 95, with the address formula of [raw.md](../terminal/raw.md).

In each of the 30 rows and for each carrier coefficient i choose candidate positions with

    2≤c<254,   C disjoint from [c−2,c+2],   (8c+d) mod 11<8,

where d=(8(256b−16768)+floor(i/16)) mod 11 at row b. Use all 16 internal h choices. These are raw T₀ letters. The eleven-plane group of any such letter stays within the current row and touches no retained low column or row-65 input. Indeed consecutive columns advance eight planes. Different c and h for this one coefficient select distinct words. As in raw.md, expose digits 8 and 9 of each touched word, then the top and unused letters, exposing the whole word when both digits vanish. The remaining letters are independent uniform on the eight-letter alphabet. In particular distinct carrier coefficients use independent remaining letters given the exposure, even when different digits of the same T₀ word contributed. Exposure need not be independent of the low grid. All required low positions and the initial 64 row-14 positions are determined before the remaining letters are exposed.

Apply the multiplicative moment bound of raw.md, using the whole column range with its eight axes. Divide into two parts on axis 2, or axis 3 if column axis 2 is Boolean. Drop cases with two Boolean axes among the 12. For each half, the one-position squared envelope has mean ≤2^(−22/8) after averaging the exposure. The check uses moment of raw.py after deleting any lost axis and the splitting axis. It checks all three sets C, all eleven offsets, both halves and each Boolean choice. The exponents on the nontrivial frequency average are at least 370 when no axis is Boolean and 240 with one Boolean. This uses no density on the remaining letters beyond the original T₀ grid cost.

With Q=q⁴, let D=(Q−1)((Q−1)/(Q−2))¹². As in raw.md discard the exposures and points where the total chi-square divergence across all the 30·128 half-pairs exceeds 1/512. Including the double Boolean event, for one class the cost is at most

    4 binom(12,2)/Q² + 512·2·30·128 D (2⁻³⁷⁰ + 24/(Q·2²⁴⁰)).

This is a test on the L1 point and native readings, before any L2 masks or later substitutions. Impose the three indicators on the original measure before using any unbounded estimate. Their costs, with the earlier densities, fit the claimed 2⁻²⁰⁰. In the phase branch for each class the other two indicators are dropped. As in raw.md convolution and Cauchy yield a conditional density ≤1024/1023 for the released 30·128 extension coefficients.

Extend to the radix-16 digit grid. Row 14 can now be integrated on k≥64 by the square-characteristic calculation of renyiphase.md, dropping the modulus-one translations from k<64 only after squaring and averaging its active part. Any remaining nonnegative dependence on the exposure can then be integrated out, dropping the good indicator. The marginal for the low positions is unchanged before its own comparison. Apply lowgrid.md on the already extended T₀ grid, retaining the setup prefix, then the early F comparison where needed. The upper density is bounded by

    1.05·1.01·1.000000005·(1024/1023)·η^(61·2048+30·512) < 1.07.

The extra raw row 29 at k<64 is supplied by the still independent Y grid, with other offsets held only through its own calculation. Thus at every k at least one additional mask row contributes.
