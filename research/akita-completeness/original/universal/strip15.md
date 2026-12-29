# The raw half of the mixed row 15

Use the unmodified setup and root proposal conventions of suffixrows.md. Assume **only** that T₀ lifts off the first 640 big slots and at least one X₁ row 1,2,3 is nonzero, at arbitrary native rank and any ordinary query. The ten T₂ products of X₂ row 15 are jointly uniform on the actual leaves below except on mass below 2⁻²⁰⁰⁰. For the original reached subprobability use an upper comparison by that law, since all earlier stopping indicators may be discarded after their required implications. There is no nonce price. For the dense input of bipartite.md the assumed nonzero row is available at the ordinary root charge. The condition on T₀ is independent of the rank of its full image.

The same conclusion applies if just one of rows 0 through 4 is nonzero, provided the additional scalar cost e below is at most 2558. Here “just one” requires at least one, with other rows unrestricted. For example the bound on e holds when E₀ vanishes and at most one B₀ slice has any active packet.

## The observation

Fix the returned root mask and L1 point, and observe T=T₀. Next take the upper quotient A₀ and the nine formal products B₀,D₀, and the first 32 big setup slots. This determines X₁, including both compression layers. Also take the five whole T₁ products indexed 0,…,4, with joint rank d at fixed T **before** the other observations. Their source rows are fixed by the returned root alone. At fixed T the first 640 slots are free, so d is just the scalar rank of five degree-2048 multiplications. It is a multiple of 1024 between 2048 and 10240 under either hypothesis by a nonzero short unit entry.

By row15.md, X₂ row 15 is now fixed without any L1 mask. Its local big positions u=32,…,63 are exactly the packed digits of the last 1024 words of T₁[0], the three whole products T₁[1:4], and the first 1024 words of T₁[4]. The packing and eight digits determine all these words. Their joint scalar rank h on the earlier T marginal satisfies h≥d/2 and, when any middle product is nonzero, h≥1024+d/2. Indeed the middle products have joint rank a≥2048 when active. Conditional on these values the remaining endpoint pair varies in a degree-2048 submodule of scalar dimension d−a. One of its two sign subspaces has dimension at least (d−a)/2. Projection of a pure sign to either half of a product is injective. Thus h≥a+(d−a)/2.

## Counting the pullbacks

Restrict directions to positions u=32,…,63 on any one of the ten bands. Restore T by a fixed linear correction outside [0,640). This automatically preserves the first 32 slots, and those corrections affect neither the target products nor the five earlier T₁ products. The dual row space P of the five products restricted to these directions is a degree-2048 submodule of scalar dimension at most d, since all positions are complete big slots. Preserving A₀,B₀,D₀ after the corrections adds a space of dimension at most

    e=2047+9·511=6646.

Identically zero readings may be dropped. The direction maps are fixed at T. The first compression layer is known once the prefix and the reductions are known, and the second is then known too. No full rank of these earlier maps is used.

A failing output tuple of duals has some nonzero band component λ. Its pullback on those positions belongs to P plus the e-dimensional allowance. At fixed λ active on both ordinary signs, invert the perfect pairing and unpack to see at most 2^(4(d+e)) possible short arrays. When only one ordinary sign is active, intersect the sum with the corresponding pure ordinary sign. That intersection has dimension at most d/2+e. In fact for the intersection with P alone choose big-position pivots on each big sign, at most d/1024 positions across both. Each projected position is the sum of its first eight ordinary cells with ±ι times the next eight, so is determined by at most 8·64 scalar entries on the pure ordinary sign. Quotienting by P adds at most e dimensions to the intersection. The scalar pair argument of all8.md now gives ≤2^(4d+8e) possible arrays. The shortness used is on logical raw radix-16 digits, before packing.

On the prior marginal at T each prescribed array costs at most q^(−h), independently of how the other earlier readings will later be observed. Thus the joint failure cost is bounded by

    10 (2 q^64 2^(4d+8e) + q^128 2^(4d+4e)) q^(−h).

On success the ten outputs therefore project freely on the kernel of the actual observations. This proof can retain these observations, not the remaining T₁ products or the L1 suffix. Run python3 -B strip15.py for both numerical checks. The field-to-digit extension for ten products costs below 1.001.
