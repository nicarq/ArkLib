# Repeated packets with measured image and plane prices

Use [fmissing.md](fmissing.md) or [fperiod.md](fperiod.md), imposing only the packet conditions or their stated alternatives, and the single test below. Fix k∈{0,…,12} in advance. The joint probability of reaching L3, passing the test and exhausting L3 is below **2^(−141+k)**. There is no claim on the probability of passing the test. The stock prover and decisions stay unchanged.

## From response cells to physical columns

Let Lⱼ,Mⱼ,Hⱼ be the three separate weighted energies of the pair j,j+512 in the L2 response before decomposition. Use the digit formulas and packing weights of [earlier.md](../l3/earlier.md). By [Stock.foldParts](../StockFold.lean) and [Stock.decompose](../StockSource.lean), the response cell i goes to 3i+d for digit d. Thus the physical energy in b is

    z_b = L_{171b} + M_{171(b−1)} + H_{171(b−2)},

with subscripts reduced modulo 512. The identity 3·171≡1 modulo 512 gives the two preimages of each digit. The quantity L_b+M_b is used only as a **virtual reference**.

Use the T₂ source list for b from [tiles.md](../l3/tiles.md), of size n_b. Of these images let m_b count those with source row at least 15 and E_b be the actual weighted energy of the other images in this column. Write o_b for the measured opening energy, zero outside [0,240). Put

    β_b = 224 · 1{80≤b<272},
    u_b = z_b + E_b + o_b + β_b,
    v_b = L_b + M_b + β_b + (5800 if b<240 else 700).

Write K_n(u,a) for the positive integer returned by [propagate.kernel](../l3/propagate.py) at tilt a and index ceil(u/50), divided by ONE. Extend the range by repeating the final conditional table entry 512 in the same formula. Equivalently this is the upward-rounded average of 2^(a C) on the n-image digit grid with the quantile cutoff t_n, using [conditional.txt](../l3/conditional.txt) at the sum of the separately upward-rounded energies u and X to step 50. The test requires

    ∏_b K_{m_b}(u_b,a) ≤ 2^(8k) ∏_b K_{n_b}(v_b,a)

at a=3/2,2,9/4,5/2,11/4,3,13/4,7/2. Run [fcharge.py](fcharge.py) to check the layout and final budgets, optionally with a CSV file of 512 ordered rows with headers column,low,middle,early,opening,high. All three response columns of this file use pair indices before scatter. The other energies use physical column indices. The optional second argument locates the l3 directory.

## Proof in the actual observation order

On the prior to T₂ use [fmissing.md](fmissing.md) with the eight groups of [fimages.md](fimages.md). In each group the late images from rows 15 through 29 project jointly through its early images, by [flate.md](flate.md). This uses no rank assumption on the early readings themselves. The extra B₁ rank statements of [fprior.md](fprior.md) likewise hold through those readings without the earlier K test there. The rank restrictions used at this stage are fixed before observing T₂. Price their failures as in fmissing.md.

Every column has m_b=2 or 3. For the three-image comparison of [spectrum3.md](../l3/spectrum3.md) when m_b=2, choose an additional image from a source below 12, possible at every column. First use the late image projection through this image and then bound the remaining marginal by [rowphase.md](rowphase.md), dropping reach and good indicators as needed. This is applicable since all native blocks agree, also for period two or four. Each such comparison concerns just one specified additional image. Outside its common exceptional mass below 2⁻⁵⁰⁰ the cost of these three images on the digit grid including both field densities is below R=1.001. The spectral exception therefore costs at most R·2⁻¹⁴⁸. Truncating the late image energies X_b at t_{m_b} costs at most R·512·2⁻¹⁶⁰.

If one-attempt rejection exceeds 39/40 on the remaining event, the sum of the conditional prices C(u_b+X_b) exceeds 512·39/40. Use Markov with exponent a/8. Divide the exponential for each column by K_{m_b}(u_b,a)^(1/8). By the test, the product of the removed denominators is bounded above by 2^k ∏_b K_{n_b}(v_b,a)^(1/8), already fixed on the prior. Drop the test indicator. Apply Hölder to the eight groups. In the eighth moment for **one** group, condition on just that group's early readings. Each denominator is now fixed and the full late projection is available. The joint uniform digit comparison costs less than R. On that grid the late digit energies are independent across columns and the normalized truncated expectation is at most one by the definition of K. No projection through all 150 early readings at once is used. Consequently the remaining prior price is at most

    R · 2^k · 2^(−64a·39/40) ∏_b K_{n_b}(v_b,a)^(1/8).

Use probability one on expensive grades as usual. One may choose a from the measured mask grade and prior omission counts before T₂. This is now only the virtual integral of [missing.md](missing.md) and [frequency.md](frequency.md), with exactly the corresponding five masks, paired planes and omission positions of fmissing.md. Their spline and average estimates apply directly to this expression, independently of any claim identifying the reference with physical energy. Pull 2^k outside also on grades priced at one. The checker uses their nine reference floors and omission prices, the exclusions of fmissing.md and the added marginal exception. On the remaining histories with one-attempt rejection at most 39/40 pay (39/40)^4096.

If all early image projections in the groups hold as well, one can use the same theorem with E_b=0 and m_b=n_b throughout, intersecting the event with those projections. In that case the spectral comparison needs no additional marginal.
