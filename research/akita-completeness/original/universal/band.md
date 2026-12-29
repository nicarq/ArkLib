# Single-band and entire-prefix comparisons for raw T₁

Fix any input, query and passing root proposal before the setup. Use the raw products of Stock.{images,foldParts}, without any conditioning on L1 or L2 success. For b=24,…,28 let I be either all nine products

    t=4+8(b−16), …, 12+8(b−16)

or their interior seven. These products lie in [66,109). The first choice supplies every raw digit of row b of S₂. The second supplies positions 64,…,959 inclusive. Use one row and one band per comparison. These statements concern the original tape, and retain only the explicitly listed readings. No setup tail test occurs.

Write R for the big degree-2048 ring. Let G be the set of native T₀ row indices whose digits touch these multipliers. Thus G is the union of the floors of (256t+c−16768)/11 over t∈I and 0≤c<256. Its size is at most 211 or 164. Write δ for the sum of the deficiencies of M_G over the two sign fields, relative to |G|, and P for the first 256 big slots of U.

* At δ≤3, the seven are jointly uniform outside exceptional probability <2⁻⁵⁰⁰, even **retaining T₀[G] and any one setup band** of 64 big positions. In particular this allows b'=0,…,3 in U[64b':64b'+64] when the native reading pins all of P.
* At δ≤6, all nine are jointly uniform outside the same allowance when retaining T₀[G] and any setup observations supported outside P, including the whole exterior tape. For a band intersecting P an alternative sufficient test is given below.
* At δ_out≤5, all nine are within variation <2⁻⁵⁰⁰ of uniform jointly with **the entire P** and hence all earlier T₁[0:65]. Here δ_out is the sum of deficiencies of M_G on the exterior of P alone. T₀[G] is not retained in this last comparison. This test only requires the local rows, and permits T₀ to pin P via other rows.

More generally arbitrary mixtures of the two proofs below are allowed by releasing the products using the second proof first. The true S₂ suffix, Z₁ and E₁ are not preserved by these assertions. An application to a selected L1 path must first pass to the prospective law or otherwise preserve its decision. Any T₂ calculation using only the retained band and raw row is allowed; no T₂ rank, subsequent independence or charge under other data follows just from the comparison.

## A digit estimate

In row t remove at most 20 of the 2048 width-256 planes so as to use only whole eleven-plane groups. Denote the T₀ field words of the whole groups by A. Let H be all T₀[G] words outside A. These determine every multiplier in I other than t. At fixed H the deficiency of A from the full scalar space is at most 1024δ. When holding P as well, replace δ by δ_out. This follows by rank-nullity: fixing P gives an affine translate of the image on exterior directions, and conditioning any further coordinates cannot increase the deficiency in the remaining coordinates. The same proof works with the actual measured scalar deficiencies d_t below.

Suppose some s big positions of the row are uniquely determined by all other positions, and any fixed auxiliary data. More precisely we test membership in the graph of a function giving those positions from the others, chosen at fixed H, and possibly P in the second comparison. On the uniform A grid this costs at least

    B(s)=floor(256·68s/3)−20·256·3

bits before the density of two. For a full choice of s positions, there are 8s planes, at most s top planes, touching at most 2s groups. With t' top planes in the chosen positions the negative binary log is at least

    256(3(8s−t')+2t'−(2s−t')/3).

Indeed expose all unchosen low digits. For each touched word whose top was not chosen, enumerate its at most five possible top values, each costing 1/4 before the simultaneous low requirements, with 5/4≤2^(1/3). The chosen digits are now prescribed. A chosen top has conditional atom at most 1/4. Removing ≤20 boundary planes costs at most 3·20·256, since they can without loss be supplied by independent fictitious full groups for the counting bound, or directly subtract at most three per removed digit in the count. The actual graph can use the fixed boundary digits. Applying the affine restriction costs at most q^d_t≤2^(32d_t) since the unrestricted A law is uniform before extending to the grid. This is a probability bound on a fixed affine section, not a claim about digit independence there.

In particular, on either CRT sign, a big multiplier coordinate or a difference of two coordinates is determined by its sign projection among possible values of the first coordinate with the second held fixed. Two raw candidates differ by coefficients in [−7,7]. Vanishing on a sign pairs coefficients a,b with a²+b² divisible by q, forcing both zero. This is why one sign restriction can prescribe all the raw digits in a position.

## Holding T₀[G] and a band

Hold the chosen setup observations and T₀[G]. The setup still has the uniform affine law. For a band or exterior observation assume the retained directions before T₀[G] form a big-ring submodule, as for fixed slots or prescribed reduced big product values. Let p be the smaller of the two field dimensions on the projection to P after imposing T₀[G] on these directions. Test the products t∈I one by one. For the i-th, numbering from zero, impose the previous reduced products as well. At least p−i sign directions remain on each sign, and the direction space is determined by H alone. If the next product is not onto, on at least one sign its multiplier row annihilates the remaining directions. Choosing s=p−i independent direction pivots, this prescribes s row coordinates given the rest by the sign injectivity above.

The test is therefore sufficient whenever B(s)−32d_t≥520 at every step, where d_t is the scalar deficiency of A given H alone. The failure estimate averages over the original H and A without conditioning on the chosen setup values. No affine law for A at fixed retained band is needed here. On good leaves joint uniformity is exact. Taking a union over the steps and signs proves the assertion. One band has p≥256−64−164=28 for the seven products, hence s≥22. Observations supported entirely outside P have p≥256−211=45 for the nine, hence s≥37. The latter proof can simply condition on the whole exterior. These estimates need no relative positions of the native pivots. In particular they apply when the full T₀ reading determines all the setup slots used for T₁.

## Holding P by a conditional collision estimate

To release one t hold P,H. Take independent copies of the setup conditional on these data, denoted U,U'. Denote the corresponding multipliers by S,S' in that row. The conditional target values are

    Y=Σ P_c S_c,   Y'=Σ P_c S'_c

in the ring, since the setup prefix is common. Their conditional collision excess averaged over P,H equals the sum over nontrivial field characters λ of E χ_λ(Y−Y'). The true pair law is invariant under shifting both U,U' by any fixed direction preserving T₀[G]. Indeed such a shift translates the common P and each of the conditional affine fibers bijectively, leaving all of S,S' and H unchanged. Average each character over these common shifts. Its contribution vanishes unless the functional of the shift prefix with coefficient row S−S' vanishes identically. This invariance is used **after integrating the common P**, not with its value held fixed.

The projection of the shift directions onto P has dimension at least s=256−|G| on each sign. More precisely its actual smaller dimension suffices. The image is a ring submodule. Each nontrivial character is nonzero on some sign, so the annihilation condition implies that the projection of S−S' on that sign annihilates all these sign directions, by multiplication over a field. At fixed P,H and the second copy this prescribes s coordinates of S given the rest. The preceding digit estimate gives an upper bound 2^(1+32d_t−B(s)), now with d_t the scalar deficiency of A given H,P. Summing at most q^2048 characters, the collision excess is at most

    2^(65537+32d_t−B(s)).

Take the square root for a variation bound by Cauchy. If B(s)−32d_t−65536≥1040 at every tested t this pays for summing over the nine separate replacements. Indeed all other targets are functions of the retained P,H, and a telescoping triangle inequality compares them one at a time to new independent uniforms without requiring their previous good tests. Further functions of P alone, such as T₁[0:65], can always be retained. Here s≥45 and d_t≤1024δ_out suffice.

Run band.py for the layout and integer margins. The two classes can be mixed: first release rows satisfying the collision test, retaining the full prefix and the other touched T₀ products. Then use the first test for the remaining rows with their smaller touched set. The final retained coordinates must be allowed by both steps. The formulas also apply to other subsets of [66,109), using their actual G and the indicated rank and union costs.
