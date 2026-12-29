# Preserving a high rank through the raw products alone

Use the weak lift with the original setup and root conditional law, and the notation of rawpin.md. This test concerns only big products and a linear observation Π, before any preliminary scalar requirements. Start with F on the big slots [16:256), optionally deleting a fixed set S of u≤32 whole slots. Let d be the scalar rank of Π on the resulting kernel. Assume its kernel is stable under simultaneous rotation by X¹⁰²⁴ within each big slot, as holds for the full character seed projections of seedprice.md. Then on imposing all 45 raw T₁ equations the remaining seed rank is at least

    min(d,119824) − 4096                              if u=0,
    min(d,87024) − 4096                               if u≤32.

The failure is below 2⁻⁹³⁰⁰ per fixed observation on the prior. In particular d≥100000 with no deletion gives at least 95904, and d≥119824 gives at least 115728. The bound is uniform in a fixed root request and returned root proposal. No union over the eventual target ranks is needed. Run widepin.py.

Indeed the two big signs are eigenspaces of X¹⁰²⁴ for different eigenvalues, and projection onto either is a polynomial in this operation. The observation on the F kernel splits by sign. Write its two ranks as d₊,d₋. One can retain the stronger lower bound

    min(P, min(d₊,M)+min(d₋,M)) − 4096,

with (M,P)=(119824,230848) if u=0 and (87024,165048) otherwise. Select this many independent scalar observations before the subtraction, taking at most M on either sign. This is a fixed choice on ker F, including for a redundant Π. Alternatively for arbitrary Π without invariance one may select just min(M,d) independent scalars, charging all on either sign.

Impose only the 43 interior products first. The test below shows these preserve the rank of the selected observations. Finally impose 65 and 109, charging at most 4096 scalar dimensions for the endpoints together.

For each interior index 66 through 108, test a possible raw relation on [16:254) minus S. No D₁ multiplier or endpoint multiplier occurs here, so no quotient or opening holes are necessary. The 11-plane groups meeting this window are internal to the chosen row. In a test varying these groups, all other big multipliers are fixed, along with the earlier observation and the selected sign projections. The groups are free on the unrestricted T₀ comparison of suffix.md. Even when testing a row last, there are at most 107 big equations besides it. Thus on a single active sign there are ≥(131−u)·1024−M scalar pivots, and on both signs ≥(131−u)·2048−P. For a single sign one may choose all pivots with ordinal ≤8 by the 1024-pair observation of rawpin.md. Pay 2.955 bits per pivot there, or two bits for both signs. The script subtracts the q¹⁰²⁴ or q²⁰⁴⁸ choices before the union over signs, rows and the field-grid density. This proves the asserted interior rank test independently of any earlier rank-success indicator.

## A 24-slot deletion for one fresh letter cell in every response column

Take S=[104:128), or alternatively S=[168:192). The earlier held U[0:16) remains held. The test above with u=24 gives the caps M=95,248 and P=181,696 before the endpoints. For the first choice use the following X₂ cells as donors. Here k is the logical column in 0,…,1023.

| k | X₂ row | B₁ slice | setup slots |
|---|---:|---:|---|
| [0:320) | 24 | 2 | [108:128) |
| [320:704) | 27 | 3 | [104:128) |
| [704:960) | 25 | 3 | [0:16) |
| [960:1024) | 23 | 2 | [104:108) |

Indeed for slice start b=55 or 82 and ordinary cell index j of the setup the X₂ address is 15808+128b+j. These positions use only T₁[66:109]. The second choice shifts both non-prefix lists by one X₂ row and does not move the held-prefix list. The script checks both partitions. Each choice is a separate estimate. Holding those setup slots as direction constraints removes their contribution to either late B₁ direction map, so those map restrictions no longer depend on the selected letters. This use of directions does not require conditioning the Y grid on those setup **values**.

If d₀ is the seed rank before deleting S, the remaining rank is at least d₀−49152. Thus d₀≥113000 gives ≥63848 and d₀≥110852 gives ≥61700 **after the 43 interior equations and before the two endpoints**. These numbers use no spectral or distributional assumption on F. The full 45-product deduction may still cost 4096. No claim on the subsequent upper, opening or binary readings is made here.
