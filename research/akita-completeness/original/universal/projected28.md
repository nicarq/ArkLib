# Projecting only the active directions of the repeated split

Use [low28.md](low28.md) and its D₂-preserving version in [repeatedheld.md](repeatedheld.md). Keep the same G on big positions with allowed set L, the same three groups of rank tests and the same order of actual projections. The following alternatives replace **all three full G correction inclusions** by lower bounds on ordinary scalar ranks. They can use different choices for the bands. They do not assume the tests succeed for every input. The final 70-product price is below **2⁻¹⁵⁴** including [high42.md](high42.md). The separate first B₂ condition when used for the full binary comparison is unchanged. See [projected28.py](projected28.py).

In each test start with changes on the active positions of the band, the specified correction positions C and the allowed exterior of low28.md. Impose G and the further equations listed below, on **increments**. For a nonempty subset of s ordinary signs let R_s be the scalar dimension of the projection of this kernel onto those signs on the active ordinary cells only. Test both singletons and the full pair. This is the rank increment of the selected coordinate projection over the imposed matrix. There is no requirement that arbitrary changes on the active positions be correctable. An equation group of d scalar rows can instead be left out when testing and d subtracted from the computed R_s. This allows any test to be made before observing those rows.

## Twenty interior products

Use the safe set S of repeatedheld.md, of size 168. Choose any nonempty H⊆{0,…,7} with at most one entry from each pair {h,h+4} for h<4. Put Yoff={h xor 4 : h∈H}. For band b use

    J = {j∈S : floor(j/64)=b, j mod 8∈H},
    C = {j∈S : j mod 8 outside H and Yoff}.

Use all ordinary cells on J. On the pricing marginal after B and F[0:60], keep all eleven phase readings except their word chunks indexed by Yoff. Let δ be the conditional scalar rank deficiency on those 11·256|H| field words. In addition to G impose the two late formal B₁ maps, and the fifteen interior products on the other low bands. Require

    (8/s) R_s − 32(δ + 5·64s) ≥ 640.

These extra maps are fixed on that earlier marginal. Indeed neither B₁ slice on J∪C sees a moving phase offset or the two boundaries or indices 60 through 64. The other bands see only C, on which the raw multipliers of rows 24 through 28 avoid Yoff. The entire rank test can therefore use these extra maps directly. G is already determined as in low28.md. No rank selected using a moving phase word is needed.

For a nonzero dual of the five products in this band with s active signs, the cyclic multiplier calculation of low28.md is onto the s projected sign duals on J. For each fixed residue mod eight the phase translates are distinct and number at most eight. Different residues use disjoint chunks. No varying letter occurs on C. Thus restriction to the new kernel leaves precisely R_s equations on the moving letters, with affine offsets allowed. The same logical-pair grid count gives eight bits per pivot for one sign, four for two. The deficiency δ is charged on the earlier affine law before replacing digits. This proves the test even if a different choice of H is used in each band. For adaptive choices take the union over the 80 nonempty H, each assessed on its own earlier marginal.

For example, if full correction through G is available, charge the extra maps by 1022+15·128 and use the following alternatives.

| H | minimum active big positions | allowed δ |
|---|---:|---:|
| 0,1 | 6 | 460 |
| 0,1,6 | 9 | 1228 |
| 0,1,6,7 | 12 | 1996 |

The middle choice keeps 42 correction positions while improving the earlier D₂-preserving threshold of 960. The last has no low correction positions and needs the rank condition on those directions themselves.

## Boundary

Use J,C for row 23 as in repeatedheld.md. At fixed B,F[0:60],V write k for the scalar rank of T₁[65] before observing it. Impose, besides G, both late formal B₁ maps, the twenty interior products and the other three copies of row 23. Test

    (8/s) R_s − 32(2048−k + 64s) ≥ 640.

On the specified positions the late maps read neither boundary. All the interior products on these directions have known multipliers, while the other copies of row 23 only use C. Thus the kernel is fixed before the 65 reading and independent of the 109 reading. On J one nonzero dual of the target on the selected signs gives R_s equations on the 65 digits by the invertible sign pairings. This proves the bound as before. If the computed projections are full, k≥148 suffices. If full only through G and charging 1022+23·128 directly, k≥1076 suffices.

## Last four

Use the row 29 geometry and [twinB.md](twinB.md) comparison of repeatedheld.md. At the step for band zero impose the two late formal B₁ maps and the 24 products of rows 23 through 28 besides G. At each of the other steps also impose the other three copies of row 29. Use the stated 104 or 128 active cells respectively and require

    R_s − 2048s ≥ 514.

The other row 29 copies see the correction positions only. Those positions avoid every upper B₁ digit, moving binary cell and affected derived compression cell as in low28.md. The extra maps are fixed on the marginal before the two late reductions are substituted. The same sign-pairing test now gives R_s independent scalar equations on the binary grid. Testing both signs as well as each singleton avoids any need for a sign-preserving section.

## A direct alternative for the interior group

There is also a version requiring **no designated correction positions or offset partition**. On B,F[0:60] use all eleven phase products and let δ be their full scalar deficiency. Use G on all of S with the same exterior. For each tuple λ of duals of the twenty interior products, not all zero, let e count nonzero (band,sign) pairs, where any of five rows counts the pair once. Also take arbitrary duals ν of the two late formal B₁ slices and let h count the nonzero ones. On ker G take the scalar map into forms on all raw phase digits obtained by pairing λ and ν with their products, leaving the phase digits symbolic and omitting fixed terms. This is a bilinear map of the same kind as in [transverse.md](transverse.md). In particular identical phase occurrences must use the **same** variable. Require its rank R to satisfy

    4R − 32(δ + 320e + 511h) ≥ 640.

The test is finite though the dual enumeration may be expensive. If joint projection fails through G and both late formal maps, some λ has a pullback factoring through those maps, giving one of these ν after changing sign. Its restriction gives R equations on the complete grid. Four bits per raw pivot suffice with the displayed dual count. On S the late maps see no variable outside the phase list except known F values, so this test is made before the phase readings. It can be combined with the boundary and last four alternatives independently.

All the prices above are on their stated marginals, never conditioned on passing any later rank test. The number of cases including supports, signs and grid densities is below 2¹⁸, so the additional price is below 2⁻⁴⁹⁵ apart from the cited earlier comparison costs. Combining the actual low directions and the high42.md directions gives the claimed simultaneous projection.
