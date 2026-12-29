# Both late B₁ reductions through all T₁ on any repeated input

Fix a nonzero repeated native block, arbitrary packets and ordinary query, and any returned root proposal. At the stock setup the two reduced B₁ products numbered 2 and 3 are jointly uniform on affine leaves retaining the whole root witness, the L1 masks and point, **all** T₁ products and the actual A₁ and D₁ readings, outside joint mass below **2⁻³⁰⁶⁶**. This marginal need not retain B₁ products 0 and 1 or any B₁ upper parts or subsequent compression values. See [Stock.outerProduct](../StockFold.lean), [repeated.md](repeated.md) and [twinB.py](twinB.py).

## Earlier marginal

Use t,d,V,W and the eleven phase products Y as in repeated.md. Here t is the common native reading, d its eleven large digit slots, V the eleven large setup sums on the prefix [0,256), W those on [0,1408). Record the earlier data B consisting of the first 32 large positions, W,t and the 2047 possible nonzero coefficients of the upper setup product with Z₀. The first two observations allow arbitrary changes in V, corrected beyond the prefix. If any native position at least 1408 is nonzero, t can always be restored there. Otherwise impose t explicitly. Thus, given B and off the common circulant exception of repeated.md, Y is uniform on an affine space of scalar deficiency at most

    g=2047  in the first case,    g=4095  otherwise.

This permits comparison to the full independent eleven-product field grid at cost qᵍ, then to the complete radix-16 grid at cost below two. B determines X₁, so all L1 choices can be retained. The comparison is made **before** observing the other T₁ products or the L1 suffix. The true rank statement will be after the observations in the claim. For clarity, when recording the actual readings one can keep B itself, or just the true root readings. The directions below preserve the finer observation.

## Directions for the rank test

Vary each big position j in [88,216) freely. Correct V by subtracting its change at a position of the same residue modulo eleven in [224,256). The correction is outside both B₁ products, which stop at 224. This preserves W automatically. Restore t externally if possible, or charge one big ring equation. Preserve the high root product by charging 2047 scalar equations. Every interior T₁ product is preserved by V, as are products 60 through 64 whose multipliers repeat every eleven positions from the repeated opening. Charge the two boundary equations 65,109 and the sixty earlier rows, of which 33 through 59 are zero if no native position at least 1408 is active. Thus the big equation count is at most

    p=62  in the first case,    p=36  otherwise.

Impose the upper setup product with Z₁ and the formal D₁ directly at further cost 2047+511. Their coefficients and all the above restrictions are fixed at B and the L1 choices. The D₁ compression is preserved since its setup lies in the first 32 slots. No B₁ compression is retained. The total scalar cost beyond the big equations is at most 4605.

## The two shifted phases

At j=8a+h the two B₁ multipliers use digit offset h in products 55+a and 82+a. For 88≤j<216 all these indices are between 66 and 108, so both use Y. Use for the rank test just j in [88,168), ten distinct phases per h. For each of the eight degree-256 cells within this offset, a nonzero dual tuple on the reduced products, on a given active degree-128 sign, acts by two scalar coefficients on the two corresponding Y cells. The second phase differs from the first by a fixed nonzero step modulo eleven. These ten translates are linearly independent: the two-term cyclic multiplier has at most one zero frequency, and the possible single relation on eleven translates has full support. This follows immediately by Fourier diagonalization, or successive elimination on the path obtained by removing one edge of the eleven-cycle. The same conclusion holds with only one nonzero coefficient.

Consequently with s active signs the multiplier map from the complete grid variables as a base-field linear map to the ambient setup duals is onto the active sign subspaces of those 80 big slots. Apply the two-big-sign projection argument of [suffix.md](suffix.md) or [repeatfive.md](repeatfive.md). On the kernel of at most p big equations on 80 slots, the small-sign projection has rank at least (80−p)·1024s. To see this, over either big sign choose 80−p freely prescribable big positions. On a big sign, projection to the selected small signs of the eight degree-256 cells has rank 512s per free slot, since the two halves are paired by ±ι, leaving four freely prescribable small cells. The small-sign projection is stable under the big-sign splitting by this pairing, so the ranks add. The scalar equations then cost at most 4605. Thus the rank of the required linear equations on the fresh digits is at least

    R=(80−p)·1024s−4605.

For both signs each scalar pivot costs four bits. For one sign first use x±ιy as the small-sign coordinates for each digit pair. This is injective on short pairs, giving eight bits per scalar pivot. There is no packing at this stage. There are at most 2q^(256s) choices of dual because two target products are used. The smallest exponent (8/s)R−32(g+256s) exceeds 36000 in the two cases. All restriction maps tested here are fixed on the earlier marginal. The remaining exceptional probability is dominated by the circulant exception already bounded in repeated.md.
