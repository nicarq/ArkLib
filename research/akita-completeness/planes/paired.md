# Full local rank with matching root rows

The [low-digit test](projection.md#the-low-digit-test) can fail at all ten output rows even after ignoring the three highest digits. A different projection works if suitable root rows repeat. It uses the same fixed root, active anchor $k$, early index $r$, supports $A,P_0,\ldots,P_4$ and strips $H_a$ as [the main argument](projection.md). It permits arbitrary admitted digit polynomials and any number of active rows.

## Sufficient condition

For each $a$ choose $j\in H_a$ with $j\ge32$ and a companion $j'$ between 640 and 1,407 inclusive. Neither address may belong to $A\cup P_0\cup\cdots\cup P_4$. Require $j\equiv j'\pmod{11}$ and, for every $0\le b<8$, exact equality in $R^{2560}$ of the two root rows
$$
 M[128b+\lfloor j/11\rfloor,*]
  =M[128b+\lfloor j'/11\rfloor,*].
$$
A companion is allowed to differ by output row. These are tests on the root alone. In particular, reproducing the same local configuration at $j'=j+704$ suffices when both addresses are allowed.

## Why a difference removes all eight B0 products

Keep the [entire earlier observation sequence](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). In the test for a bad pullback with active output row $a$, replace projection to $j$ by subtraction of its coordinate at $j'$ from that at $j$. The output term is identical to the original projection, since all ten output rows use only addresses below 640. Both sides avoid the root, root response quotient, five early T1 products and the adaptive binary chains.

For product $b$ the digit array at $j$ consists of eight successive width-256 pieces from the image of row $128b+\lfloor j/11\rfloor$. Its first piece has offset $8(j\bmod11)$ in the 88 pieces of that image. The matched root rows give identical images for every setup tape, so each of the eight pieces agrees at the two addresses. This holds separately for each of the eight products, even if the products have different multipliers from one another. Thus the difference of their projected observation maps vanishes, before any reduction. See [cancelPaired](Planes.lean).

The difference of the two D0 projections is fixed by the ordinary query and root and has dimension at most 511. It need not vanish. Consequently the [one-group list](../fifteen/sparse.md#all-placements-of-a-single-active-row-under-a-column-restriction) is fixed before setup. Its raw input is a 256-word slice of $T_1[r]$. The anchor has a nonzero digit on a passing draw except with joint probability at most $2^{-128}$ by [the single-mask argument](../fifteen/argument.md#root-conditions-that-suffice). Outside this exception $S_1[r]$ has a short unit entry, giving a uniform big image before conditioning on any of $T_0$. The projection uses only the marginal law of each slice.

The ten-row union bound before selection is at most
$$
  2^{-128}+10q^{-256}\big(q^{128}16^{511}+2q^{64}256^{511}\big)
  < 2^{-128}+10\cdot 2^{-2051}.
$$
By the [same transfer](transfer.py) the joint probability of reaching L3 and exceeding 5,958,000 on the designated 136 images is below $2^{-89}$. No sign concentration condition is needed in this case.

## Replay with all six slots independent

Use $k=38$, columns $38,228,\ldots,233$ and 1,024 active rows. For $b=\lfloor i/128\rfloor$ use $61+2(b\bmod2)$ in column 38. The remaining six entries are ones, with one added in slot $\min(b,6)-1$ when $b\ge2$. All entries are constant polynomials. The [fixture generator](root.py) checks that the root scalar representation is centered and has exactly these balanced digits.

For each residue modulo 128 the eight rows have rank seven on the seven columns. Thus every nonempty subset of the strip still reads enough rows to fill all six selected slots after imposing exterior zeros. Setting the last three slots to zero still leaves three free. The rank-two projection fails. However, at $j=\max(32,64a+28)$ the companion $j+704$ reads the same root rows shifted by 64 within each product. Neither address is occupied.

The [controlled change](paired.hpp) takes the eight ordinary D0 difference multipliers at a pair of addresses. For two of these polynomials $d_i,d_j$, use the variations $d_j,-d_i$ in the selected pieces and their opposites at the companion. Their ordinary D0 contribution is zero by commutativity, as checked in [openingPair](Planes.lean). Choose a pair with a nonzero effect on output row $a$ in this fixture. The program checks all eight unreduced B0 differences and applies the ten paired changes together. A fresh reconstruction checks equality of $T_0$, D0, the first binary value, $S_1$, the first five $T_1$ products, $E_1$ and the entire block 15 source. All ten output rows changed in the [replay](history.log). The example shows actual cancellation. Surjectivity outside the exceptional event follows from the list calculation above.
