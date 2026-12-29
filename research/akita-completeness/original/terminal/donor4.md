# Isolating the T₁-fed openings in the earlier L4 average

Apply this on the variant comparison of weighted.md after replacing L2 first selection by the prospective comparison of ../l3/earlier.md. Use the earlier average from tilted4.md, keeping all earlier density costs external to the bound here. This is a reduction of that remaining average, not a proof that it meets the stated budget. The endpoint exception below is charged on the original probability before taking exponential averages. Run python3 -B donor4.py.

## An incidence bound

In the ordinary case take all the free T₁ raw digit cells in X₂ rows 16 through 29 on the comparison grid. For a point with one Boolean coordinate use only the eleven full rows 16…21 and 24…28. Freeze other data, including other X₂ entries, the L2 endpoint and the prospective L2 and L3 masks. Use the digit extension in ../l3/earlier.md at every integer L2 response, independently for each of the 1024 cells. Thus any residual L2 pass indicator can be dropped, or retained by charging its local constraints separately. For the variant grid all free T₁ digits are independent on −8,…,7, including the partially occupied rows. All unused T₁ digits and independent auxiliary data can be held fixed under the comparison of weighted.md. In particular X₂ row 29's other entries depend on the auxiliary quotient and earlier openings, not on the T₁ variations used here.

Let yⱼ be the 128 outputs of A_S σ at j, including square-root weights. Make 64 groups I_b=[8b,8b+8), matching a whole O₂ output row for b<30. In a single free T₁ cell at row r and local column k the variation affects only the L2 raw response at k and the opening row r. That response supplies the three X₃ cells at 3k,3k+1,3k+2 in row-major order. Modulo 512 these touch at most two groups, including at a wrap. Therefore each independent input touches at most three group factors. Integrating one variable at a time by Hölder with exponent three and a constant factor if needed gives

    E exp(T Σⱼ ‖yⱼ‖²) ≤ ∏_{b=0}^{63} ( E exp(3T Σ_{j in I_b} ‖yⱼ‖²) )^(1/3).

At each integration a factor already of the form (E_prev f³)^(1/3) becomes (E_new,prev f³)^(1/3). Everything here is conditional on the fixed data, not on passage or any rank predicate involving the free cells. In a single group after replacing any free opening below, the only varying inputs are at the at most 20 distinct independent positions k=floor((512r+j)/3) for r<6, j in I_b. Different groups in this product are not claimed independent.

## Replacing the openings in these integrals

Write q=2³²−99 and Q=q⁴. At a point without Boolean coordinates, for each r=16…29 use k in [80,168) if r≤22 or r=29 and k in [592,680) otherwise. By the actual T₁ offsets the image index is 4+floor((1024(r−16)+k+64)/128), always free on this family. Each has (3k mod 512) between 240 and 501, so none influences the Z₂ cells in the same opening group. Split each set into two disjoint sets by the low bit of k. In this single-group integral hold all other digits fixed. For either part, the chi-square score of its K-lane contribution relative to uniform is the same at every lane and r. In fact the 4-digit input is the same independent law, and the factors from bits 0,8,9 of k are common nonzero scalars within each part. These only permute the nonzero frequencies in Parseval. The remaining pattern is the same set of 44 vertices of the seven axes corresponding to bits 1…7.

Use opening.md's multiplicative recurrence with 16 bits of collision entropy per leaf. Split by bit 1 first, then 2, through 7. No geometric order on the axes is required since their ratios are independent. Conditioned on the ordinary point pattern the expected score is at most (Q−1)((Q−1)/(Q−2))^10 times the recurrence, below 2⁻¹⁶³. Discard a score above 2⁻¹⁵ just once since all ordinary parts have identical score.

With one Boolean bit a fixed to v, use the eleven full rows. Take two faces [z,z+n) and its shift by 512, restricted to bit a equal to v. Normally z=256,n=64. For a=8,v=0 use z=96,n=32. For a=6 or 7 and v=1 take z=448,n=64. For a=9 replace the two faces by [256,320) and [448,512), both shifted by 512v. The script verifies the disjointness, at least 32 remaining vertices in each face and the exclusion of j<240. The same score threshold suffices. The total endpoint discard is below 2⁻¹⁴⁷, including two or more Boolean coordinates and using 1/Q per one-Boolean pattern. The point is a fresh L2 point, so discard on the actual tree without multiplying by proposal counts. If included with tilted4.md, subtract this absolute loss from the available margin in the final test.

The two independent partial lane densities minus one have L² norm at most 2^(−15/2). By Cauchy the convolution has density at most 1+2⁻¹⁵ pointwise relative to uniform. The 32 lanes are independent under the variation, and the physical packing is an invertible transformation. Therefore before decomposition all 128 words in this single opening may be compared with the uniform product grid. The radix-16 extension has cost η^128, η=2³²/q, and yields 8 independent cells with independent logical digits. The product cost, even omitting the Hölder powers on these densities, is at most (1+2⁻¹⁵)^(14·32) η^(14·128)<1.015.

## Gaussian price and remaining terms

In each replaced group form y'ⱼ by using logical means −1/2 for its X₃ row-6 opening cell. Put τ=85/4, D=4·31², c=1/(1−6TτD), and

    h=T τ·12152·(1+3TτD c).

As in e4.md the centered digit map √w C₆P has squared operator norm at most D and squared Frobenius norm 12152. The latter uses PPᵀ diagonal and the weighted dot product 392 for every shift. Apply its determinant inequality at 3T, then take the outer one-third power. Thus the entire conditional earlier exponential is at most

    1.015 exp(8m h) ∏_b (E exp(3T c_b Σ_{j in I_b} ‖y'ⱼ‖²))^(1/3),

where m=14 or 11, c_b=c for replaced groups and otherwise c_b=1 with y'ⱼ=yⱼ. The prefactor is below exp(3.25) for both T in tilted4.md, with c<1.056. This is for the uncentered exponential. The −603000000 T centering, the external earlier-grid density and all remaining averages still apply. In the ordinary case the other 16 opening rows remain fixed translations. The Z₂ coordinates within any one position are correlated, its middle and high planes are not uniform grids, and L2 masks are still shared. No bound for those remaining integrals or the non-T₁ opening rows is claimed here.
