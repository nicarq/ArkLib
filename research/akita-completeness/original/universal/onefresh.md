# One fresh product can suffice at a whole tile

Use the 150 positions of [whole150.md](whole150.md), with one comparison per whole tile. Fix the inputs, root proposal and L1 point before setup. Each tile has at most one late product (r,b), r=23,…,28. The accompanying earlier products satisfy [grouped.md](grouped.md) as in whole150.md. This alternative permits arbitrary dependencies among eight of the nine T₁ products supplying the late row. There is **no assumption** that the other eight products form uniform field words.

## What is held

For one tile choose one full interior donor t in the late row, with t≥66 and the 128 cells of its digit expansion entirely within that row. Take Gᵣ as in whole150.md. Before reading the donor Y=T₁[t], expose

* the native readings T₀[Gᵣ],
* all eight other T₁ readings supplying the late row, including the endpoints and 65 when present,
* the earlier raw T₁ readings supplying the companion early products, then those early and opening products themselves,
* all eight big setup slots multiplying the donor cells in band b.

The order of these rank observations does not change the actual readings. The tape has a uniform affine law on each such leaf. Test that Y is onto there. It suffices to have this implication outside original joint mass ≤2⁻³⁴³ on each test. A fixed sufficient criterion is below. The donor can be chosen by fixed input tests. If the tested projection is known to hold except for a different cost, add that cost instead.

The sole nonlinear dependence left in the target T₂ product at this point is the packet of Y digits multiplied by **known** setup slots. The other T₂ summands use the already exposed products, whose packed digits are fixed. Thus those summands are linear functions of the remaining setup. At a fixed nonzero output character and given Y, their conditional character average is either zero for every Y or a constant phase times a linear character of Y, by the affine section. It need not be independent of Y.

## Arbitrary linear modulation

At a good leaf Y has 2048 independent uniform field words. For each word let f be the supremum over all linear modulations of the absolute one-word expectation of the target character on its eight digits. The whole conditional coefficient is bounded by the product of the f. This upper bound is a function only of the eight frozen slots. For its second moment discard the good indicator and average the slots on their original uniform marginal.

After transpose multiplication and transpose packing, the digit coefficients are independent uniform scalar coefficients when both small signs are active. For one sign they are paired with ratio ±ι within each logical 128-word cell. Indeed, writing zⱼ=xⱼ+ιxⱼ₊₆₄ for j<64, the projection of the packed cell consists of z₄ᵢ and z₄ᵢ₊ₐ−ιz₄ᵢ₊₄₋ₐ for a=1,2,3. This is invertible on the 64 projected coordinates. The other sign is identical with ι negated. Thus each independent scalar coefficient enters at most two one-word factors.

By the fourth-moment argument of [diagonal.md](diagonal.md), here at radix 16,

    E f⁴ ≤ q (2³²/q)⁴ (Σ_{|i|<16}(16−|i|)² / 16⁴)⁸ < 2^(−4.657).

Indeed the paired four-term differences have magnitude ≤30 and vanish individually if their sign projection vanishes. Cauchy on each independent coefficient now bounds the mean squared absolute conditional character on the good leaves by 2^(−4.657·2048/2). Parseval on the 128 output words and Cauchy over the leaves give a mean variation on good leaves below 2⁻³³⁶. Importantly, this does not condition the frozen slots to be uniform on a successful leaf. All rank restrictions are dropped after their implications.

The late reading is therefore uniform in comparison jointly with the earlier products, with this variation cost and the failed-projection cost. Combining the earlier comparisons and all 64 tiles as in whole150.md gives common discard below **2⁻³²⁹**, with structural zeros preserved. Run [onefresh.py](onefresh.py).

## A fixed sufficient criterion

Choose a set A of native rows whose **entire** eleven-slot packets lie in X₁ row t. These rows are in Gᵣ. Let δ be the sum over the signs of |A| minus the incremental native rank of A over Gᵣ minus A. Let C be the set of local big positions of row t belonging to A. Take the following ring-linear directions before the variable peers are imposed:

1. Preserve T₀[Gᵣ] and all fixed T₁ products needed for the earlier raw products in this tile.
2. Set to zero the setup increments in the eight frozen slots and in every band with an earlier raw product in this tile.

Compute the smaller of the two sign dimensions of their projection onto C and subtract eight to obtain m. It suffices that m>0 and

    floor((16(1024m−128)−512m)/3) − 32768(1+δ) ≥ 345.

For δ=0, m≥7 suffices. One can subtract the actual maximum rank of the eight peer equations on the directions when a sharper deterministic upper bound is available. There is no extra charge for an earlier raw product because its whole band is frozen. The one possible earlier opening product has fixed multipliers and costs at most 128 scalar equations.

Indeed fix all native readings in Gᵣ outside A. Every peer multiplier is now fixed. The ring directions with the peers imposed project freely to m big positions in C on each sign, possibly different positions. Apply the section proof of [ten.md](ten.md) with 128 scalar restrictions, charging q^1024 sign functionals. Only the A words need the uniform-grid enlargement at cost below twice q^(1024δ). The sign union costs another factor two. This proves the claimed rank error before imposing the actual earlier readings. In particular the peer products are held fixed by equations, not by an independence assumption.

[The first-pivot refinement](firstpivot.md) reduces the seven-position requirement to one or two at zero conditional deficiency and allows a separate choice of visible native packets on each sign.
