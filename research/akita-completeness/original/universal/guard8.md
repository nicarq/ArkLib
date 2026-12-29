# Four comparisons retaining endpoint equations

Use guardhash with the same T hypothesis. For every input one can dispense with its two extreme half-chunk omissions D if retaining the following equations. Use **one** guard on any fixed 26 distinct rows among 65 through 109, using one chunk 1 through 6 per row. Take eight matched slots disjoint from all its slots. Assume at most 19 slots in the lower half and 25 in the upper half, hence at most 34 slots total by construction. Put n=2048. Retain Ω, Z and B, with

    Zᵢ=Aᵢ−Σₜ(mₜYₜ)ᵢ            for 0≤i<84,
    Zᵢ=Aᵢ−Σₜ(mₜYₜ)ₙ₊ᵢ          for n−1−84≤i<n−1,
    Zᵢ=Aᵢ                      elsewhere.

All 45 indices t enter the formal products. Here Yₜ is viewed at full length, though the displayed expressions use only retained words R as H has no endpoints. At fixed Ω, use the actual conditional distribution of the two endpoint blocks of Z on the underlying affine leaf, independent uniform remaining Z, independent uniform formal late B and independent uniform R. The reached law is dominated on this projection by 1.01 times the reference plus mass below 2⁻¹⁵⁵ per choice. The reference keeps the outer Ω marginal including the L1 passage weight. It uses no conditioning on an L2 draw. This gives **no** claim that A in the two endpoint blocks is independent of R.

Run guards.py, guardhash.py and guard8.py. The fixed-batch bound of guards is below 2⁻¹⁶⁹ for 26 independent prospective masks. This uses no restrictions on which 26 rows. In guardhash's rank proof the row-109 window leaves 112−19−66=27 positions, the row-65 window leaves at least 123−25−65=33 and the interior tests only improve. The smallest surplus is at least 2216, enough for the same 2⁻¹²⁰⁰ price. Keep its common h, finite recurrence part f and affine expansion.

At fixed good Ω,r the subgroup with β=0 and f=0 consists exactly of the endpoint Z characters constant on Ω. Indeed a common h supported on the two ends has gₜ(y)=h(mₜy) and νᵢ=−hᵢ−hₙ₊ᵢ. Conversely any such constant character is in N independent of r, with this h by the unit property. Thus quotienting by this subgroup gives precisely the reference normalization above, now on the affine support of the endpoint values. No omitted word enters these equations.

At fixed Ω,r distinct cosets give distinct frequencies on (Z,B) restricted to that affine support. If two agree, their difference has β=0 and ν equal to the ν of some constant endpoint Z character. Subtract it. The remaining h is a reduced functional of rank at most 84 by goodness on the linear space N. A nonzero reduced functional has rank at least 1024. Hence h vanishes and so does every gₜ. Consequently orthogonality over (Z,B) gives the conditional squared deviation of the density from one as the sum over nontrivial cosets of

    |P_guard(f)|² ∏ⱼ |Pⱼ(f)|²

in the notation of guardhash. Nontrivial terms with β=0 vanish by guard injectivity. For each β≠0 there is at most one coset per f. Enlarge f to the same fixed finite list, then sum out r and discard rank success on this nonnegative bound. On the original marginal after discarding passage, the eight slots are independent of one another and the guard. The guard-square sum is at most one by Parseval.

At one matched slot the recomposition argument gives q⁻ʳ for the expected squared factor, where r is the dimension of the sum of the two Hankel images. Indeed vary both first-copy chunks together, holding both second-copy chunks fixed. Recomposition forces their joint horizontal matrix times the first-copy words to have a prescribed value. For maximal individual rank s≥2, use r≥s and at most 16q⁴ˢ choices, costing at most 16/(q⁸−q⁴) after the eight slots. For s=1 the distinct nonzero images cost at most 16q⁴q⁻¹⁶. There are q+1 possible rank-one images, by the geometric progression description including the terminal vector. Specifically a symmetric rank-one Hankel matrix is c vvᵀ. Its first nonzero v entry cannot be strictly internal by the neighboring two-by-two Hankel identity. If v₀ is nonzero then v₀vᵢ₊₁=v₁vᵢ throughout. Thus paired equal images or a single nonzero matrix cost at most (q+1)((q−1)²+2(q−1))q⁻⁸.

For density x use (x−1.01)₊≤25(x−1)² and sum the original costs including the L1 selection multiplier. This yields the stated excess. It does not provide a two-sided total variation estimate at that price.

## Layout

For each pattern in guard8.py take every matched pair with t in [66,82) and (t mod 4,c) in the pattern. A chunk starts at source 15808+128t+16c. Its three response destinations per source give 48 consecutive residues modulo 512 beginning at three times that start. The eight matched slots together hit exactly 128 destinations. Pick the first 26 available guard rows, using their first interior chunk contained in this footprint and disjoint from the hash slots. The four footprints partition all 512 destinations. This permits a 4/3 Hölder exponent on factors unaffected by endpoint equations or opening dependence. The geometry alone does not handle those dependencies.
