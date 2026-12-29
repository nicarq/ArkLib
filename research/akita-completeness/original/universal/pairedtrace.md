# A shared center for two trace estimates

Use [lastpair.md](lastpair.md) and the notation of [generaltrace.md](generaltrace.md). Fix the four-row choice with **62** products at their logical means and keep the other 238, including the eight readings of the two remaining tiles. In the exterior score write a=54.25 E_X/10⁶, including the new binary fields computed using the actual first four big positions and D₂. Define

    a₀ = (54.25/10⁶) [E(Z₂)+E(O₂)+4816·1904+56·496+224·192],
    a₁ = 2a−a₀.

Here E denotes physical energy. The number 4816 is the mean per radix-16 cell on the digit grid and 56 is the energy of a packed logical mean. The binary charge is an upper bound by the weight identity. The center a₀ is known from X₂ and the chosen response, point and openings. It is independent of the two readings to be released at M in the second average. In particular it uses no measured T₂ energy.

For i=0,1 let Lᵢ bound log E 1_good exp(.096(aᵢ−1090)) on the unnormalized earlier law of [reflected.md](../terminal/reflected.md). The following are upper bounds on (L₀+L₁)/2, each rounded up. As in generaltrace.md, δ is the larger native rank loss over the two big factors. Require N separate marginal grid comparisons for the 238 products, with the density and structural-zero convention of that note. No joint grid at fixed X₂ is needed for this arithmetic.

| δ | N=7 | N=16 | N=23 |
|---:|---:|---:|---:|
| 0 | 13.23 | 14.19 | 15.35 |
| ≤5 | 13.26 | 14.23 | 15.41 |
| ≤14 | 13.61 | 14.60 | 15.81 |

In particular [together.md](together.md) supplies N=7 on the weak lift. Its [damaged variant](damaged.md) supplies N=7 at permitted deficient inputs. On the damaged variant the geometry of the exceptional packets permits up to fifteen exceptional rows. At δ>14 the table is not automatic. The additional trace exclusion of generaltrace.md is below 2⁻¹³⁹, and need be charged only once. The image and earlier exclusions are separate. For comparisons obtained by restricting a submeasure, take the common restriction on the unintegrated 238 readings as in the last section of outerbands.md. It is enough to retain this restriction in the a₁ branch. A restriction using an omitted product must be dropped before using a marginal that does not retain it.

## Calculation

Follow generaltrace.md with the same two sets of bin weights. The centered opening term is the same in both bounds since the opening coefficient in a₁ is 2−1=1. The same identity applies to both parts of the response, so the mask comparisons, high energy and Schur estimates are unchanged. The deterministic contribution in each bin becomes

    s(1024·9632+4816(1904+240)+224·192+56·496)−104.64,

where s=.096·54.25/10⁶. There is no centered image term in L₀. In L₁ the binary contribution is still bounded by the same constant, and the centered image energy has coefficient twice its old one. In each bin with image weight u use

    u [.001+(1904/N)(32 log D(2Ns/u)+96 log D(4Ns/u))],

where D(x) is the mean of exp(x(d²−21.5)) for d uniform from −8 through 7. This follows by Hölder over the N image groups on the earlier law. No random choices have been introduced in the protocol. The rational check in [pairedtrace.py](pairedtrace.py) uses the same upper arithmetic as generaltrace.py. The trace estimate does not control which matrix shapes occur.
