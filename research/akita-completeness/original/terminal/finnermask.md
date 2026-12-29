# Removing the private-tap condition

In jointquad.md drop the first added test, requiring ≥70 unmatched taps per site in every four-site list. Keep the other tests and the earlier overlap event. Pay an additional bounded-event exclusion of probability below exp(−108) on the prospective mask law, or 1.01 exp(−108) on the reached selected law. This replacement preserves the numerical bounds of jointquad.md, neartrace.md and diagprice.md. It does not cover other possible uses of the private-tap condition. Run PYTHONPATH=../l3 python3 -B finnermask.py with jointquad.py.

## Damping before packing

For any combination of at most four distinct output sites, reduce each Fourier frequency modulo 128 and write its magnitude h in [0,64], absorbing its sign separately. At each of the 128 physical positions of each of the eleven donors let y be the signed sum of these frequencies after transposed mask multiplication, before transposed packing. Actual values before reduction may differ by 128 times an integer. Write δ=1 for a singleton of the packing and 2 elsewhere. Put

    S=∑ min(108, δ |y|₁₂₈²).

The characteristic modulus is at most G^S. Indeed for a singleton this follows from the one-letter table of jointquad.md. On each pair, if either packed residue modulo 256 has magnitude above 18, the table pays 216, covering both capped costs. Otherwise the small representatives of the sum and difference have matching parity. Their half-sum and half-difference recover the two input residues modulo 128 up to signs, and the square-sum identity proves the estimate. These bounds cover both choices of lifts of every residue.

For at most two nonzero magnitudes the earlier overlap bound already gives at least 341−239=102 unmatched taps on each, hence S≥70∑ min(54,h²). This covers even characters with additional contributions at frequency 128. For three or four nonzero magnitudes use the following simultaneous lower bounds.

| Sum of magnitudes | S at least |
|---|---:|
| 10 | 2300 |
| 11 | 2700 |
| 12 or 13 | 3000 |
| ≥14 | 3780 |

## Probability of the table

Order the magnitudes a≥b≥c≥d≥0, padding with zeros. For L(j)=min(108,max(j,0)²) one deterministic bound from the earlier overlap event is

    S ≥ max(239L(a−b−c−d)+102L(a−c−d), 102[L(a−c−d)+L(b−c−d)]).

Indeed at each of the 341 taps of the first site the other three can reduce the modular magnitude by at most their sum. On at least 102 of them the second is absent. The second alternative counts the two disjoint unmatched sets. These bounds handle every case with fewer than three positive magnitudes and many other cases.

For all remaining cases compare the original prospective signed masks with independent ternary entries taking 0,1,−1 with probabilities 1−p,p/2,p/2. The density cost on the original support is exactly

    C=[2⁹⁸ p³¹ (1−p)⁹⁷]^−11.

In fact each signed proposal per row has probability 2^−129 and the same ternary probability (p/2)^31 (1−p)^97. Dropping the shell and truncated-colex indicators after comparison is valid. Given a fixed site list and signs, each of the local values y now has the law of the sum of four independent ternary variables scaled by a,b,c,d respectively. Distinct sites use distinct mask indices at one local position. The sign of each wrap is absorbed by symmetry. Across the positions, any independent mask entry occurs at most four times.

For x>0 let A and B be the one-position means of exp(−x min(108,δ |y|₁₂₈²)) at δ=1 and 2 respectively. Hölder of order four on each independent entry in turn yields

    Pr_prospective[S<T] ≤ C exp(xT/4) (A B³)^88.

Indeed apply Markov to exp(−x S/4), and use the fourth powers of the local factors. For each entry the at most four incident functions are integrated by Hölder, padding with ones if necessary. Each becomes the fourth root of its integrated fourth power. Iteration over the remaining independent entries gives the product of all fourth norms. There are 11·32 singleton and 11·96 nonsingleton positions.

The checker takes a finite list of (p,x), using one sufficient choice separately for each sorted tuple. It rounds the one-position exponentials upward to units of 10⁻¹⁰ and enumerates the four ternary additions by convolution. The last one uses symmetry at the origin. For a desired probability exp(−q), cutoff() computes a lower bound for the admissible product A B³ by taking an integer 88th root after upper rounding exp(q+xT/4). This proves bounds exp(−146) on 293581 sorted tuples and exp(−134) on 14 others. There are at most 128⁴ assignments of positions for a sorted tuple, including any ties. Global sign does not change S, giving at most eight sign choices. The sum is below exp(−108). The comparison is used for this union alone.

## Returning to the fourth moment

When the residue sum is at most nine use the original signed gap argument. For the large-frequency contributions with at most two positive sites the original bound is still valid. In the mixed estimate every lone low frequency outside 0,128 has magnitude at least 16 modulo 128, so it still pays 3780=54·70, including when three or four sites are involved. Other mixed tails there use at most two positive sites. The only numerical changes are in the two terms

    6·112·114² T(2,1,1) + 114⁴ T(1,1,1,1)

of the middle fourth estimate. Replace the damping in T for sums at least ten by the table. The script computes both sums using exactly the same upper Fourier coefficients and rounded powers as jointquad.py and a convolution capped at total 14. The new upper sum is below 275616 and the prior allowance above 567227. This proves the claimed substitution without any changes in the later constants.
