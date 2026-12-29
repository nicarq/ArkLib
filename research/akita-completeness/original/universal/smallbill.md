# A 96-image residual test without input conditions

Fix the original request and any ordinary query. Given the returned root proposal, cover the 90 products of [grouped.md](grouped.md) and one image from each source 23 through 28 by [everyraw.md](everyraw.md). Use the fixed choices based on the input and root proposal there. No setup ranks need be tested. Read the actual physical columns of X₃. For each b let n_b count the covered images at its tile and r_b include all energies in that column except the n_b covered plane energies. Include all six physical response cells, opening, all remaining image cells and the binary data, with the latter optionally bounded at 224 where occupied. Structural zeros can be counted in n_b.

On the reached measure, the joint probability of passing the following test and exhausting L3 is below **2⁻¹⁴³**. This bound also covers the joint mass of passing the test with admission below 1/40, since outside the paid exclusions the failure probability is at most 39/40. The complement of the test is unpriced. A sufficient condition is

    n_b             0       1       2       3
    r_b at most 52450   47600   42750   37900.

The full test uses the D of [fullbill.md](fullbill.md) at the parameters below and allows individual excesses. Its left hand side is

    ((13·144 + 768·1.59247360)/30 + Σ_b D(n_b,r_b))/512 ≤ 39/40.

For the proof repeat the single-plane penalty argument of fullbill.md. Use the unconditional price throughout, with seven lists for the 90 and six extra lists for the remaining products. Their common exception is below 2⁻¹⁵³ and the 768 planes each have the same marginal cutoff. An eight-column tile contains at most two of the first 90 and at most one of the last six since even the sixty possible last indices occupy different tiles. Use [smallbill.py](smallbill.py) for the parameters, replacing tilt 22 by 30, the quadratic by 6x/5+5x² with x truncated below at −3/25, and the offset 9 by 10. The checked log moment upper bound is 1.59247360. The same Hölder and Markov proof bounds the sum of penalties. Neither measured energies nor products of a different list need to be retained under any image comparison.
