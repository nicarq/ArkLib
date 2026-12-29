# Opening fluctuations with a response chosen on the same data

This bounds the contribution of selected O₂ rows to the L4 Rayleigh expression at the original shared point. In particular it applies on rows 24–28 for any nonzero repeated block at any query. It needs no independence between the response and the source digits of the openings. It does not pay for the other rows, the excess of the leading eigenvalue over this direction, the squared Gram error or the image comparisons.

## Bound

Use n rows satisfying the marginal test of [pairpoint.md](pairpoint.md), with the same absolute discard. In the notation of [principal.md](principal.md) and [fullray.md](fullray.md) put

    t=5.25/(7.72715·10⁶),   C=7.8315625,   M₀=−Σᵢγᵢ/2,
    cⱼ=√t C M₀,   uⱼ=√t·1.05 Σᵢ γᵢ(dⱼᵢ+1/2).

Here j runs through the 8n opening cells and d denotes the 128 actual signed radix-16 digits in a cell before packing. Realify the complex coordinates. Put E equal to their packed energy minus 8n·224·21.5. For any selected response, vⱼ is √t times the amplitude Zⱼ with that opening cell replaced by M₀, minus cⱼ. In fact the comparison holds simultaneously for **every** v, even after seeing all X₂, L2 masks and independent comparison data. The choice used inside the integral must be fixed before seeing the remaining point coordinates.

For 0≤b≤1, 0≤s≤5.91·10⁻⁶ and h as below, prescribe at most four triples (b,s,h) before the grid. Set

    P=b(‖u‖²+2⟨c+v,u⟩)+sE.

On the retained earlier data, on the normalized point stratum with its indicator 1_A,

    h⁻¹ log Eᵣ 1_A exp(hP) ≤ l + a‖v‖².

In [radial.md](radial.md) the part of d(μ−23.2) coming from the change of the Rayleigh form equals this quadratic increment with b=d/3. The endpoints of b and s require only four tests at fixed h. The binary slope can vary freely because it is absent from P.

| n | d₀ | h | θ | l | a |
|---:|---:|---:|---:|---:|---:|
| 1 | 7 | 1 | 40 | .042 | .05000 |
| 1 | 7 | 5 | 80 | .060 | .12500 |
| 1 | 10 | 1 | 128 | .036 | .01563 |
| 1 | 10 | 5 | 123 | .059 | .08131 |
| 1 | 10 | 10 | 110 | .088 | .18182 |
| 1 | 10 | 15 | 100 | .117 | .30000 |
| 5 | 10 | 1 | 160 | .175 | .01250 |
| 5 | 10 | 3 | 160 | .239 | .03750 |
| 11 | 10 | 1 | 120 | .378 | .01667 |
| 11 | 10 | 3 | 119 | .504 | .05043 |
| 12 | 9 | 1 | 105 | .410 | .01905 |
| 13 | 8 | 1 | 59 | .440 | .03390 |

Rows give alternative uses of the discard. [adaptpoint.py](adaptpoint.py) checks additional choices by rational upper and lower bounds.

## Proof

Use feature vectors Φ(z) with inner products exp(θ⟨z,z′⟩), for example the direct sum of tensor powers weighted by √(θᵏ/k!). The finite set of opening outputs spans a finite-dimensional subspace. Apply [pairpoint.md](pairpoint.md) to

    F(Y)=exp(hb(‖u‖²+2⟨c,u⟩)+hsE) Φ(u).

Take its inner product with Φ(2hbv/θ), of norm exp(2h²b²‖v‖²/θ). The pairing yields exactly exp(hP). The uniform reference contribution is nonnegative, so the resulting bound is

    E_* exp(hP) + δ√(E_* ‖F‖²) exp(w‖v‖²),    w=2h²/θ.

To bound the reference moments extend each prime-field word to the complete grid, at combined log cost ≤128n(2³²/p−1). The unconditioned grid has independent digit entries. Let α=.95 and ν=t·1.05²·112·85/4. For a quadratic rate r, linear rate 2l′, energy rate s′ and deterministic vector z, a log upper bound for the reference expectation of exp(r‖u‖²+2l′⟨z,u⟩+s′E) is

    128n(2³²/p−1) + 8n·416(s′)²·378.25 / [2(1−α)(1−85s′/(3(1−α)))]
      −8nα log D + k‖z‖²,
    D=1−2rν/α,     k=2(l′)²ν/(αD).

Indeed use Hölder weights α and 1−α. The packed energy is a sum of digit squares of weights 1 and 2 with squared weight sum 416 per cell by [Stock.pack](../StockSource.lean). The square has mean 21.5, variance 378.25 and centered absolute bound 42.5, giving the Bernstein term by the exponential series. Each centered digit is a sum of four independent signs with amplitudes .5,1,2,4, hence has proxy 85/4. The packed evaluation at a single primitive frequency has real-plane squared projection norm 112 in every unit direction. The row Gram of packing is diagonal with singletons weighted one and pairs weighted two, repeated at offset 64 where the phase rotates by a right angle. Thus u has proxy νI. Integrate a standard Gaussian linearization of the positive square in 16n real dimensions to obtain the last two terms. The checker verifies positive denominators.

For the first expectation take r=l′=hb, s′=hs and z=c+v. Increase b to one and s to the upper endpoint in the bound. Use k<w and

    k‖c+v‖² ≤ w‖v‖² + kw/(w−k)‖c‖².

For the second moment take r=2hb+θ, l′=2hb, s′=2hs and z=c, again using upper endpoints. Bound ‖c‖² by 8ntC² times the upper interval for |M₀|² from [principal.py](principal.py). Add the two resulting bounds after removing exp(w‖v‖²), square-rooting the second reference moment and multiplying it by δ. The log divided by h is bounded by l in the table, and w/h≤a.

## Five marginal rows with no common lifting condition

For the periodic inputs of [phase10.md](../universal/phase10.md) only **one row at a time** is compared. The same is true when each of the five local windows has total deficiency ≤2 by the ordinary Y test in [ten.md](../universal/ten.md). On each good native fiber the nine interior readings supply a full row of independent grid digits under an upper comparison of cost <1.01. Take h=5 separately, then Hölder on the one actual point with equal weights for these five rows. Intersect the five indicators before the split and drop the other indicators in each positive factor. For their combined P this gives

    log Eᵣ 1_good exp(Σ Pᵣ) ≤ .295 + .08131 Σ‖vᵣ‖².

The joint mass removed is below 2⁻¹⁴⁶ since 5·2⁻¹⁴⁹ plus the native exceptions is smaller than that. This is charged on the actual tree before later proposal costs. A common grid law for all five rows gives the cheaper joint line if available. Neither use provides a conditional law of the unexamined openings after observing these five.
