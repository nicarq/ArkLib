# Combining two phases without assuming independence

Use [the support comparison](mbudget.md), including its actual coverage and earlier rank, endpoint, mask and selection hypotheses. This replaces the price table there. It also applies to [the joint opening statistic](wordprice.md). The target remains E[1_eligible R]≤268. The remaining spectral excess is unproved.

Add 1.708 to the mean over the 64 labels using the branching rule in [coverage.md](coverage.md). For eleven qualifying rows per label without splitting this gives K=3.493. The sufficient test on the other terms at S=0 becomes A+J≤3.007. With the strong lift and the coverage counts of variant.md it gives K=3.300625 and A+J≤3.199375.

| n | Ordinary | Split boundary |
|---:|---:|---:|
| 3 | 21.192 | 21.404 |
| 4 | 15.879 | 16.214 |
| 5 | 11.416 | 11.880 |
| 6 | 8.020 | 8.578 |
| 7 | 5.652 | 6.259 |
| 8 | 4.064 | 4.690 |
| 9 | 3.000 | 3.633 |
| 10 | 2.279 | 2.914 |
| 11 | 1.785 | 2.421 |
| 12 | 1.443 | 2.079 |
| 13 | 1.204 | 1.840 |

## Pairing before the exponential

In the calculation of [phasegrid.md](phasegrid.md), group site i and i+64 before Jensen. Give each harmonic h=1,2,3 its own pair. The two marginal amplitude bounds use the same occupancy because the singleton set is invariant under a displacement of 64. Use the upper bounds for |gᵢ| of [linear4.py](linear4.py), taking the two shares of the total bound for the pair as p and 1−p. Each is between .4 and .6 by [pairphase.py](pairphase.py). The sum of all amplitude bounds remains below 40. A smaller actual amplitude is an average of the upper amplitude times the cosine at the original phase or the opposite phase. Use these extra choices and a zero term for unused budget in Jensen. Thus each exponential to be estimated uses one pair, with column coefficients u p and u(1−p) where u=40/N. Phases and orientation choices are fixed before the sign comparison and can vary by site. This construction uses upper bounds that depend only on the five distinguished masks.

Expand the two cosines by their exponential series. At each column k the combined order j has coefficient uʲ/j!. Assign each occurrence independently to the first site with probability p and take an independent orientation for it. Write d,e for the two signed counts. Keep the pair of phases together through the absolute value after integrating signs. As in mbudget.md, the non-donor shifts are removed by the supported whole-row price and Hölder, leaving the nonnegative sign attenuation. This still uses the original colex support distribution and the true earlier mask. The expansion of each retained attenuation factor uses the same random signed selection for both sites.

## Why the squared weights add

In one retained row let v be the signed physical vector induced by the selected attenuation sites at the first output. It has entries in {0,1,−1}. The corresponding vector at the other output is its negacyclic displacement by 64, up to orientation. On each opposed pair (u,v) this is a quarter turn. The packing matrix satisfies PPᵀ diagonal with entries 1 or 2 and equal weights on each such pair. Hence

    (du−ev)² + (eu+dv)² = (d²+e²)(u²+v²).

This weighted identity is [weighted_rotation](../PairedRotation.lean). On j≤3 every coordinate after the transpose of packing has absolute value at most six. The interval checks give |ψ(2hm)|≤.9747^(m²) for every integer |m|≤6 and h=1,2,3. Thus the same product estimate as in phasegrid.md applies with eₖ=d²+e² for j≤3 and zero for j≥4. For the latter case discard the column's whole characteristic factor by modulus at most one. No independence of the two outputs or of their cosines has been used.

## Summing the paired series

Use the previous probability polynomial in v=.9747^l, with b′=31/128 after Hölder. At j=1 the contribution relative to the series coefficient is v. At j=2 the two occurrences are on the same site with probability p²+(1−p)²≤13/25. The conditional cost on that branch is (1+v⁴)/2. On different sites it is v². The former is larger by (1−v²)²/2. At j=3 at least one signed count is nonzero, giving at most v. The new one-column upper factor is therefore

    1 + uv + (u²/2) [ (13/25)(1+v⁴)/2 + (12/25)v² ]
      + u³v/6 + exp(u)−1−u−u²/2−u³/6.

See [pair_second_price](../PairedRotation.lean). All subsequent powers, grid allowances and estimates of the five-mask term use mbudget.md unchanged. The checker compares the rounded prices to rational exponent bounds. In particular no smaller admission threshold or other change to the verifier is involved.
