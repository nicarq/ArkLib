# Where the three response planes enter X₃

In [Stock.foldParts](StockFold.lean), the L2 response is given to [Stock.decompose](StockSource.lean) with width 128 and three planes. The next [Stock.pack](StockSource.lean) acts **within** each 128-word cell. The d-th plane of response cell k is therefore at cell 3k+d, in physical column (3k+d) mod 512 of X₃. In particular the first three cells in row zero come from response cell zero. They lie in three different columns.

For k<512 let Lₖ, Mₖ, Hₖ sum the packed energies of the low, middle and high digits respectively over response cells k,k+512. Write π(j)=171j mod 512. Since 3·171≡1 mod 512, the response contribution in physical column j is

    L_{π(j)} + M_{π(j−1)} + H_{π(j−2)}.

[ColumnLayout.lean](ColumnLayout.lean) proves the address list and the column energy identity for the response part of the original fold. The earlier substitution Lⱼ+Mⱼ+Hⱼ is not an identity. In particular one cannot multiply single-pair expectations at successive columns whose input sets overlap. A nominal rank or energy check that has been passed on a different layout is insufficient. Layout-independent intermediate lemmas include the mask estimates for a fixed raw pair, the individual high-plane tails, the setup image and donor projections before pricing, and identities that sum the three energies with equal weights over **all** columns. Formulas with column-dependent weights or products need their own justification.

The affected early prices include the response step of [earlier.md](l3/earlier.md) and its descendants through [weighted.md](terminal/weighted.md), [m5.md](universal/m5.md) and the original periodic estimate. Read the marked notes as earlier calculations only. Their scripts can reproduce their numbers but that does not justify the application to the original law. The [column test](l3/tiles.md) starts from actual X₃ energies and does not require co-location. The [response comparison for L4](universal/allseed.md) uses equal-weight sums and the actual raw addresses in the signed terms. This address issue does not by itself remove or discharge any L4 hypothesis.

## The partner of opening 109

In X₂ row 15 with 416≤k<448 the first cell is O₁[109] and the second is in T₁[3], physical offsets 96…127. O₁[93] occurs in row 14. [CellOrigin.lean](CellOrigin.lean) proves the relevant address formulas, including `pair_opening109`. [cellorigin.py](universal/cellorigin.py) checks the complete layout and [ncellaudit.py](universal/ncellaudit.py) compares all 20,480 norm configurations. The [corrected trace bounds](universal/nswap.md) keep that T₁ cell dependent. They underlie the [quartet](universal/nquart.md), [graded](universal/ngrade.md) and [ordinary endpoint](universal/nphasebound.md) estimates.

## Corrected estimates

[The eleven-row calculation](terminal/scatter.md) re-establishes the [fixed-family result](terminal/projection.md) from the full image projection. [The five-row calculation](universal/scorewide.md) gives a conditional criterion under the weak lift, with a remaining expectation. Both treat all three cyclic uses of each response pair. The [six-output comparison](universal/packed.md) with the [first-harmonic estimate](universal/phasegain.md) and [exceptional-point bound](universal/divisor.md) retains these addresses. The translated norm Nⱼ in the high charge refers to k=π(j−2).

[The repeated-packet calculation](universal/periodcolumns.md) treats this layout directly with only 128 independent groups. Its two conditions or the measured comparison still need probability bounds.

The [new residual calculation](universal/spectralbill.md) uses all six physical response cells on arbitrary inputs. Its [replay](universal/replayspectral.py) reads 5,904 packed cells and adds each of the 300×8 image planes to its actual column unless it belongs to that test. Under a [root condition](universal/broad.md), [pairbound](universal/pairbound.md) also uses the corrected response and opening addresses.

The [joint moment](universal/joint40.md) and [pre-mask alternatives](universal/weighted40.md) use the layout above. Only the reference computation treats independent digits of a given scalar as independent even when they land in different columns. The [agreement estimate](universal/collision.md) counts each original raw scalar once, including when both digits occur in one monomial.
