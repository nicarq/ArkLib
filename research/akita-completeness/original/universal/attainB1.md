# A reduced B₁ product from attainable T₁ ranks

Use [StockSource](../StockSource.lean), [StockFold](../StockFold.lean) and the scalar-pivot argument of [initial](initial.md). This test works with arbitrary request, point and native rank. Fix the returned root tuple. At T=T₀ observe the actual upper A₀, all nine formal B₀,D₀ products, then the two formal products at each root compression step. Call the resulting observation Ω. Each step is affine given the earlier values. The setup is uniform on the resulting leaf and X₁ is known. Retain the earlier L1 choices and point, which need no further information about the setup.

Compute t as the scalar rank of all 110 T₁ readings on the Ω directions. Let r be the sum of the two native ranks **restricted to big setup slots [0,256)**. If

    t ≥ 1024r + 12830,

one designated reduced B₁ slice is uniform on 256 words retaining Ω, all T₁, the actual A₁ upper and formal D₁, except on joint mass below **2⁻¹⁹⁹**. The slice can be chosen at Ω. The other B₁ slices, its own upper and any later compressions are not retained. Run [attainB1.py](attainB1.py).

## Proof

The four B₁ slices use disjoint groups of 27 or 28 T₁ products. Choose a slice maximizing the scalar rank h of its group at Ω, so h≥ceil(t/4). Its entire multiplier consists of the eight-plane radix-16 digits of these products with possible zero padding. It determines the group by radix recombination.

Restrict setup changes to [0,256). The annihilator L of directions preserving Ω,T₁,A₁,D₁ has dimension at most

    N = 1024r + 7410 + t + 2558.

Indeed the native rank there is 1024r, the root cost beyond T is at most 2047+9·511+2·255+2·127=7410, the T₁ cost on directions preserving Ω is at most t and the final two costs sum to at most 2047+511. All coefficients are known at Ω with the fixed choices. In particular the T₁ part of each upper quotient contributes nothing on the kernel preserving T₁. Root compressions use their actual inputs fixed on the direction kernel through preceding observations.

The intersection of L with either pure degree-128 dual sign on each 256-word chunk has dimension at most (N+764)/2. First remove the four root compression products from the constraint matrix, keeping all other coefficients unchanged. Replace the upper products at both levels by the complete formal setup products with the respective response multipliers. This leaves the kernel unchanged since the reduced products are determined by the two levels of image readings. On either pure setup sign the factor X¹²⁸±ι pulls out of every setup chunk as in [high29rank](high29rank.md), with ι²=−1. All remaining widths are 256 or 2048, and the factor is a unit modulo X²⁰⁴⁸+1. Thus the remaining constraint space has equal ranks on both pure setup signs and the intersection with one pure dual sign has dimension at most half its dimension. Adding back the compression products increases the intersection by at most the increase in dimension, at most 764. This proves the bound.

At fixed nonzero dual λ of the test slice, a failure requires its pullback to lie in L. With both 128-signs active invert multiplication in each cell to count at most 2^(4N) possible digit arrays. With one sign active the intersection bound and inversion on that sign give at most 2^(4(N+764)) possibilities. Here a scalar pivot of the projected multiplier is x±ιy for short logical entries x,y, with at most 256 choices and uniquely determining those entries. There is no Stock.pack in these multipliers.

Each array has probability at most q^(−h) prior to T₁ at Ω. The union over fewer than q²⁵⁶ duals therefore costs at most

    2^(8192+4(N+764)) q^(−h) < 2⁻¹⁹⁹.

The calculation uses h≤28·2048. On good leaves the test product projects freely on the actual remaining affine directions. This proves the comparison without assuming full T₁ rank or charging a selected tuple factor.

## Using the native rank actually lost on deleting the prefix

Alternatively put r′ equal to the sum of the native ranks minus the sum restricted to [256,2560). It suffices to have

    t ≥ 1024r′ + 19476.

Project the directions through Ω to [0,256), allowing arbitrary corrections on the complement. Through T alone the projected kernel has 1024r′ scalar constraints given by reduced big-ring equations by elimination on both signs. Beyond T at most 7410 further equations are needed through Ω. The T₁,A₁,D₁ maps use this prefix alone, so N works with r replaced by r′. To halve the intersection remove all 7410 additional equations rather than only the 764 compression equations. The remainder still has equal ranks by factoring, since the T₁ reductions determine the response reduction at L1. Replacing 764 by 7410 in the price proves this alternative with the same exception. The cheaper test can be selected on the earlier leaf.
