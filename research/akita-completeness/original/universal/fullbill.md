# A pre-image admission test for arbitrary repeating blocks

Fix a native input repeating with period P in {1,2,4}, of full row rank P on each big sign over the whole setup. This includes **any one repeated nonzero block**. The ordinary query is arbitrary. No packet structure, prefix lift, additional setup rank or T₂ exposure is required. The experiment is [Challenge.lean](../Challenge.lean) with the sources of [StockFold.lean](../StockFold.lean). On actual passage through L2 use the following test, reading only the physical response and opening. The joint mass of meeting it and exhausting L3 is below **2⁻¹⁴³**. This bound also covers the joint event of meeting the test with admission below 1/40, by the pointwise implication in the last paragraph. This does not price its complement.

For b=0,…,511 use z_b from [columns.md](../columns.md), the sum of the six physical response energies, and the opening energy o_b, zero after b=239. Define

    v_b = z_b + o_b + 224·1{80≤b<272},
    n_b = 5 − 1{80≤b<240} − 1{b<32},
    r_b = v_b + 14336·1{b<32}.

With G=26 the test is

    ((144G + 2368h)/22 + Σ_b D(n_b, r_b))/512 ≤ 39/40.

Here h=.40559893 and D is defined below. For example it suffices to have z_b≤20214 throughout and o_b≤5800. The test permits individual excesses. Run [fullbill.py](fullbill.py) to check the arithmetic. As a scale check on the numbers alone, subtracting the nominal image means in first.csv and second.csv gives test scores below .849 on all 96 rows. Those rows do not establish the input assumptions or give an exceptional probability.

## The comparisons

Use 296 images, omitting row 29 bands 0 to 3. Those four images have tiles 0 to 3 by [tiles.md](../l3/tiles.md), accounting for the last term in r. Use the following **separate** lists on the reached submeasure.

* At most seven lists by [pairphase.md](pairphase.md) for rows 0 to 11.
* Sixteen by [phase150.md](phase150.md) for rows 12,13 and 16 to 28.
* Two for rows 14 and 15 by [mixedphase.md](mixedphase.md) when P=1 and pairphase.md otherwise.
* One for row 29 bands 4 to 9 by [high42.md](high42.md) when P=1 and the following extension of pairphase.md otherwise.

In the final paragraph of pairphase.md take all six bands. At fixed t,W,A and the first 256 big slots, all of X₂[29] is still fixed. On each target band independently vary its first twelve big slots with W corrections on [640,1408), which contains every residue modulo 11P. Impose t,A separately on each such direction. Only its own band changes. Thus the six projections are onto together if each is onto separately. The earlier comparison on the same 3072 raw words prices all six failures by a union bound, multiplying the last estimate of pairphase.md by at most six. In particular no independence of the six rank tests is needed.

The sum of exceptions is below 2⁻¹⁵³ using 2⁻¹⁵⁸, 2⁻⁶⁷⁶, 2⁻¹⁸⁵, 2⁻¹⁵⁵ and 6·2⁻²⁰⁴⁵. Each list has density below 1.001 on the independent digit grid as verified even at size 296. For the structural zeros of [grouped.md](grouped.md) one may pad with independent uniform grids in the probability proof. The zero designations are fixed in their own comparison before pricing that list, and energy only increases. The same test works with G=13 under [mergephase.md](mergephase.md) or G=7 under [together.md](together.md), deleting the same four readings in the latter case. Use their own common exclusions and list comparisons. Each version is a separate implication.

## The numerical test and proof

Use the unconditional Fourier price C of [review.md](../l3/review.md) with units 10⁻⁹, at the next multiple of 50 and 512 beyond its table. One independent plane contributes weighted energy Y distributed as in tiles.md. Cut each of the 2368 planes off at 10941 for a total exception at most 2368·1.001·2⁻¹⁶⁰. Let m_i count grid points passing the cutoff with i=ceil(Y/50), out of 2⁵¹². Use the rational values ℓ_i=pen[i]/10⁹ in fullbill.py. The program proposes the quadratic in x=max(−1/15,(50i−4816)/10000) given by 2x/5+3x², raised above the mode to at least the rounded proposal (512−log₂ m_i−9)/22. Only the actual rational values matter. The program verifies monotonicity and

    log₂ Σ_i m_i 2^(22ℓ_i−512) ≤ h

using the integer exponential upper bound of propagate.py with integer shifts, then the logarithm bound of separate.py. Let S(n,k) be the minimum sum of n such penalties at total bin index k, evaluated by successive min-plus convolutions starting at S(0,0)=0. Use

    D(n,r)=max_k ( C(r+50k) − S(n,k) ).

On the event where all cutoffs hold, apply exponential Markov at tilt 22/G to the total sum of penalties. Use Hölder over G lists with empty lists as needed, retaining only each list's own cutoffs in its factor. Independence on the list grid bounds the integral by 1.001·2^(2368h/G). Hence except on additional mass at most 1.001·2⁻¹⁴⁴ the total sum is ≤(144G+2368h)/22.

On this event each physical price is bounded by D(n_b,r_b) plus that column's penalties by monotonicity and the deterministic binary cap in tiles.md. The test implies average price at most 39/40. At each resulting history the 4096 independent L3 attempts exhaust with probability at most (39/40)^4096. Adding the exclusions gives the claimed bound. At no point is any list conditioned on the measured energies.
