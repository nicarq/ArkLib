# Extra donors from any sufficiently large independent set of fixed T₁ rows

Keep the weak root lift of suffix.md. Write F for the 65 products T₁[0:65]. Their multipliers are fixed by the request, the point and the root proposal because the T₀ segment begins halfway through row 65. Write m≤65 for the number of nonzero source rows there. An identically zero source row means the whole 256-entry row of ring multipliers is zero. No patterns of zero positions are prescribed.

Choose a set J of fixed rows by the following rules, all before observing the setup.

* On U[32:256] preserving D₀, the products in J project freely given all other fixed products. Equivalently adding their scalar rows to those of D₀ and the remaining F increases rank by 2048·|J|. D₀ is the formal product, and the lower 32 big slots will be held fixed. It is enough to have this test on the directions indicated, even if the prefix observations and other fixed products are dependent.
* The four B₁ slices start at b=0,27,55,82 with exclusive ends 27,55,82,110. For each slice require at least ceil((m+63)/8) of the rows b+t, t=4,…,26, to be in J∪[65,110), unless the entire slice is identically zero. This means at most 16 such positions are required. The last slice satisfies this automatically. Use zeros only when the whole slice has zero multipliers, not merely when it lacks donors.

On these roots **all** T₁ products in J∪[65,110) admit an independent uniform replacement, retaining all others and every other S₂ position, at joint exceptional price <2⁻¹⁷⁵. The replacement precedes L2 selection. It can simultaneously take D₁ and all nonzero B₁ slices to independent uniform formal products and A₁ to its independent uniform quotient, with their forced zeros. Extensions to the complete radix-16 digit grid cost ≤1.01 for the T₁ values. In particular any row b=16,…,28 whose nine indices 4+8(b−16) through 12+8(b−16) belong to J∪[65,110) is a complete donor. All such rows are simultaneously usable. This supplies the donor conclusion of l3/earlier.md whenever its required number of rows is obtained. It does not establish its other hypotheses.

## The opening product

Use the initial root substitution of suffix.md. Expose the prefix through 32 big slots, D₀, and all of F. By the test the selected F values are uniformly free among these readings. To prove D₁ free while retaining all of F, take directions supported on big slots [132,218). These see exactly the 43 openings of S₁ rows 66,…,108. Each opening occupies two big slots, consisting of 16 degree-256 digit chunks. The multipliers of earlier equations on the directions are fixed independently of T₀. Indeed F has fixed rows and D₀ uses the fixed root opening. Their values are irrelevant to this test.

The interior part of terminal/raw.md applies directly to these 43 rows, before any selection or further rank indicators. Use any one of its C sets, e.g. j=0, or discard these exclusions. All input rows used here consist entirely of T₀ digits. Thus the proof does not use the zero-query, fresh-root-quotient, boundary-row or fallback parts of that argument. The independent uniform T₀ holds marginally under the weak lift. The twelve opening coordinates are uniform before L1 selection. On the T₀ grid, outside an additive <2⁻¹⁷⁸, the rank test can use independent uniform field words for these 43 openings with density ≤1.01. The interior argument uses only the split-half divergence, as checked by ordinary and budget in terminal/raw.py. T₀ density is bounded by two and the opening digit grid costs ≤1.01. These are prices for this exceptional event only. This is not an assertion of independent openings on the main retained fiber.

For a rank-r D₁ dual, use complete.md on the 86 big slots preserving at most 65 reduced big equations and D₀ with 511 scalar equations. The rank on the fresh multiplier digits is at least

    8(86−65)r − (floor(511r/256) if r<128 else 511).

The two branches use shortening and the earlier two-sign estimate respectively. At four bits per pivot, summing against ≤4q^(2r) duals gives <2⁻⁵⁹⁴ including a factor two. The D₁ affine product therefore has a uniform replacement on good paths. This test is on its linear map, determined by S₁ before the values of F are used.

## The remaining T₁, A₁ and B₁

Use complete.md for the other 45 products and A₁, still retaining all fixed rows and D₁. In this application the first two B₁ slices have **not** yet been observed. Thus the preliminary scalar cost is at most 1022 in place of 2044. Its conditional rank proof is otherwise unchanged. The actual A₁, which uses the masked products, is translated to the quotient as there.

To finish expose the four B₁ formal readings jointly, excluding any wholly zero slice. Take a nonzero dual tuple and let r be its largest individual rank. In a slice attaining it, use the setup positions t·8 through t·8+7 for each of the eligible local values t of the test. These are big slots after the first 32. Their entire 64-chunk interval per t uses the raw digits of the corresponding free T₁ product b+t. There are n≥m+63 big slots. Preserve the m+45 active products, D₀,D₁ and the full formal product with z₁. This is a kernel independent of the free readings. Other slices use disjoint products. All earlier data needed by their multipliers can therefore be held fixed in testing the chosen fresh digits. In particular the nonfree fixed products are retained by the first rank test, not assumed independent of one another.

For that selected slice alone the equation rank is at least

    8·18r − (floor(5117r/256) if r<128 else 5117).

The four dual counts together are at most 4⁴q^(8r), using the cumulative count through r for each one, including the zero option. Four bits per pivot give total <2⁻²²² after including the B₁ digit-grid density. The direction kernel with the full formal equation is used only after T₁ is exposed. This extra kernel equation does not constitute an extra retained reading in the preceding T₁ comparison.

On the good affine leaves replace D₁, all free T₁, A₁ and the nontrivial B₁ formal readings by uniforms at their appropriate steps. Subsequent tests may depend on previously exposed uniforms. Bound each failure in order before discarding its indicator on the successful comparison. Since D₁ is uniformly free after F, it does not interfere with releasing the chosen F products, and similarly the late B₁ comparison permits releasing all the earlier free products. The retained prefix and the actual reductions give the binary compression data. Summing the root and complete.md allowances with the preceding D₁ and B₁ test costs proves the claimed bound. Run free.py beside complete.py. All rank tests here refer to the true setup increments, and no implication from the rank of T₀ to the fixed-F test is claimed.
