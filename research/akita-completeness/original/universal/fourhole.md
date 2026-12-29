# Twelve simultaneous anchors give the 45 late donors with four missing signs

Keep the attainable-image far-tail lift of hole.md. Allow **total native sign deficiency at most four**, with no restrictions on where the relations occur. Then the joint comparison of complete.md holds with exceptional price **below 2⁻²⁰⁰**. This statement is only about the donors and retained S₂ readings, before L2 selection. Run fourhole.py.

Omit the union of the complements of two native row bases as in hole.md, at most four native products. The B₀ correction still works on at least 768−44 big slots, with rank-price excess above 10000 bits. Call an X₁ row touched if it contains any of the omitted slots. A native product occupies eleven consecutive big slots, so at most eight X₁ rows are touched.

## The preliminary order

Choose twelve anchors among 66 through 108. Include 66,…,69 and every touched row in that range 66 through 108. This can always be done before setup. Use the full preliminary constraints of complete.md. Test 109, then 65, then all remaining nonanchors. For 109 use [32,128) as in near.md. At 65 and the interior rows use the original windows in suffix.py. All have at least 31 freely projected big positions on each sign after earlier ring equations. There remain at most 2044 scalar constraints. Enlarge the T₀ marginal to uniform with density ≤q^(4·1024) for these preliminary tests only. No new earlier observations are used. The initial fixed products, substituted B₀ and earlier compression data have the same independence in these tests as in hole.md.

Use the two separate sign sections of packet.md, each on m=31 free positions. On one sign the R=1024m−2044 scalar pivots on their projected values prescribe 2R original digit coordinates by the short-pair property. Here use the following refinement of the count. For each underlying word, lower pivot digits pay three bits each and a top pivot pays two bits. When some lower digit is a pivot and the top is not, specify one of at most five possible tops at weight 1/4, paying at most 1/3 bit. All other words keep their normalized law. This is simultaneous counting of assignments, since the pivot coordinates are prescribed given the nonpivot digits. There are at most 256m top pivots and at most 512m touched words. Thus

    6R−256m−ceil(512m/3)−5·32768 >1000

bits remain after both the sign-dual count and the enlargement. The complete-grid density below two and all steps are included in the script.

## Common directions and duals

For the twelve anchors impose all their ring readings and the full upper A₁ reading **jointly**. Earlier big equations number 98. Start the common direction support with [32,254) omitting [129,141) and 218,219. Remove every local position of every omitted slot, at most 44 positions, and each anchor's two D₁ slots. The latter cost at most 16 positions because those of 66,…,69 were already absent. There are ≥148 positions. These exclusions avoid *all* openings of touched rows, since 65 uses 130,131 and 109 uses 218,219. They also avoid the actual root high term.

On each anchor vary only the width-256 field-word groups meeting the surviving positions. They are internal, mutually disjoint across anchors and belong to the nonomitted native products, so their joint marginal is uniform. There is no q-density enlargement here. The omitted readings may vary arbitrarily. On the surviving positions they change none of the raw multipliers, no tested D₁ coefficient and no other preliminary equation. The earlier product multipliers and all other terms in the transposition are fixed on these directions, using the independent B₀ substitution and the original earlier prefix marginal. No rank test or actual passage indicator has been conditioned on in this count.

For a tuple of duals λ_t of the twelve products and ν of the upper reading, let h_t be the degree-2048 Hankel sequence obtained in suffix.md. Thus its low part is θ_t, where

    θ_t · red(m_t T) = λ_t · T + ν · upper(m_t T),

and its high part has entries −θ_{t,i}−ν_i. Here m_t is the expanded unit mask. Each h_t determines ν and its λ_t injectively. In particular **any two h_t differ by a reduced dual**. A nonzero reduced dual has Hankel rank at least 1024 by the two big CRT fields and the perfect multiplication pairing. Consequently if every Hankel rank is below 512 they all coincide, by subadditivity of rank. A nonzero dual tuple in this case has a common nonzero Hankel sequence h. Only a single projective enumeration is required.

For the case where some rank is ≥512, choose such a donor and restrict to directions also preserving the other eleven anchor products. Vary just the chosen donor. The other product-dual terms vanish and ν is determined by this donor's sequence. The other upper terms are fixed offsets once ν is given. The kernel of these other equations is fixed under this variation, so use the ordinary single-donor count with up to 109 ring equations. Union over twelve donors.

## Prices at a common rank

Use p=98 for the common case or p=109 in the preceding high-rank reduction. The scalar rank of each donor on the raw digit variables is at least

    R(r)=(148−p)r−floor(2044r/256)   if r<128,
    R(r)=(148−p)r−2044               otherwise.

This is the same whole-slot projection and invertible mask argument as in complete.md. At r≥9 the single-row digit price with at most 20r top pivots and projective count ≤4q^(2r−1) suffices. When all h_t coincide one can use just the first donor, fixing the other varying groups in the count.

For r=4,…,8 use all twelve independent input groups, one per donor. The common equation space is the dual of the same setup direction kernel. By the Fourier and Hölder argument of group29.md this costs at most c₁₂^R for a fixed tuple, where cₙ is the central probability for the sum of n uniform four-letter variables. There is no requirement that the donor images coincide.

For r=2,3 each donor has two disjoint spanning sets of input residue classes modulo 256, by the recurrence argument of twohole.md. More explicitly the degree-r recurrence of any nonzero row functional of the common Hankel map has an impulse on at least one of its last r signed-cyclic positions. Convolution with the expanded mask gives a nonzero impulse at that position minus each mask support position, since the mask spacing is sixteen and r≤3. Thus at least four disjoint length-(r+1) intervals modulo 256 meet the functional's support, from four distinct mask classes. Every nonzero functional therefore sees at least four residue classes. Choose r independent columns, remove their at most three residue classes, then choose a second spanning set, which must still exist. Each such group of original field words supplies full scalar rank R(r) in the common test. Hence the price is ≤c₂₄^R per fixed tuple. In each of these cases use the same single projective enumeration.

For rank one, R≥43. At finite nonzero evaluation the proof of hole.md gives 32 independent groups per donor, so the union over those points costs at most q c₃₈₄⁴³. At either endpoint take s to be the minimum number of occupied residues modulo 16 among the twelve masks. A prospective proposal has this value with probability at most

    min(1,12 binom(16,s) binom(8s,31)/2⁹⁸).

Use s groups from each donor for price c_{12s}⁴³. Sum these products over s=4,…,16 and both endpoints. The test is on prospective masks and uses their actual colex law. The common digit density two and all 4096 L1 proposals are paid in fourhole.py.

Finally use the unchanged late formal B₁ pair rank estimate of complete.md, with the usual order of the affine substitutions. All twelve anchor equations count in the final 110 big constraints. This proves the stated joint donor comparison.
