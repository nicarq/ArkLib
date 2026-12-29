# A smaller rank test for the 150-product comparison

Use [onefresh.md](onefresh.md) at one tile at a time. Retain its earlier products, pre-setup choices and original experiment. This argument changes only the test giving a free T₁ product. It does not require general position at any rank.

For each of the two big signs one may make **different choices** of the sets below, using the same middle donor t for both signs. There are 40 tiles with no opening partner and 20 with one. When the relevant native readings have no conditional deficiency, it suffices to have **one** free position on each sign for the first 40 and **two** for the other 20. The older test required seven after subtracting eight peer readings. A single private eleven-slot packet can now suffice.

## Test before observing the setup

Let A be any set of native packets wholly internal to t, and D⊆A. First plan to observe T₀[Gᵣ outside A]. Compute the sum δ of the two CRT deficiencies from |D| for the additional readings T₀[D]. It is their rank increase over the exterior of A that matters. This permits arbitrary dependence on the packets in A outside D. For instance the unavailable packets can be copies of the chosen ones.

Use the directions in the last section of onefresh.md, preserving all of T₀[Gᵣ], the fixed readings used in the earlier raw partners, their setup bands and the eight target slots. Also set increments to zero at the local positions of t supplied by A outside D. Let m be the dimension of the projection to the local positions of D on the current sign, less eight for the other T₁ readings, or less a better proved rank bound. The opening is handled separately. Let l be 0 without the opening and 128 otherwise, or the smaller dimension needed for the fixed linear opening on these directions. Set

    B(m) = floor((16·1024−512)m/3).

With l=0 require m≥1 and B(m)−32768δ≥356. With l>0 require m≥2 and

    min(B(m), B(m−1)−32l) − 32768δ ≥ 356.

Alternatively retain the old test when cheaper. Each choice can use just one of the two factors for its conclusion. Passing the tests gives exactly the earlier conclusion of onefresh.md, with the same total exceptional mass below 2⁻³²⁹ if every required tile is covered.

A useful sufficient condition is that a single packet wholly in t is uniform given T₀ outside A on the **unrestricted** setup law. Take it as D. With the indicated freezes and the other positions of A suppressed, suppose ten of its eleven local positions vary freely on each sign before the eight peers are imposed. This implies both inequalities even if the other eight products have arbitrary dependencies. Nine positions suffice in the absence of an opening. Neither condition requires other active packets to be independent of this packet. [firstpivot.py](firstpivot.py) checks that each eligible t contains an entire packet avoiding all the mandatory band and eight-slot freezes. The rank and activity of such a packet still have to be checked. Mere placement does not imply either condition.

## Proof of the rank bound

Price failure first averaging over T₀ outside A. All peer multipliers are fixed, since the packets in A are internal to t. The kernel directions are linear over the big field on the chosen sign before imposing the optional scalar opening. They depend on these outside readings and fixed data alone. The earlier raw partner products are preserved by the band freezes, even if their values have not been read. After the peer constraints take m distinct free coordinate positions in the projection to D and choose linear sections for their unit directions. Denote the resulting t readings on these directions by u₁,…,uₘ in the big sign field K. Each uⱼ equals the projected digit slot at j plus a fixed linear combination of unselected slots. The latter involve no unknown packet of A outside D.

If all uⱼ vanish then all m selected slots are prescribed by the other slots. This is the only failure when l=0. Otherwise a failure after the opening means some nonzero scalar functional γ on K vanishes on the image of the kernel of the opening. Hence there is a functional ν on the l-dimensional opening image such that for every j and z∈K,

    γ(uⱼ z) = ν(Oⱼ z),

where Oⱼ is the opening on the j-th section. This is elementary factorization through a kernel. Choose one index j with uⱼ≠0 and reveal its slot as well as all unselected slots. For **each** choice of ν, multiplication by uⱼ is bijective, so the equation uniquely specifies γ. Ignore zero γ. For each remaining index k the functional z↦γ(uₖ z) specifies uₖ uniquely by the same perfect pairing. Thus all m−1 remaining slots are prescribed, at cost at most m·qˡ choices. There is no additional q¹⁰²⁴ charge for the big-field dual.

A sign projection of a slot determines both short halves. For n prescribed whole slots, [ten.md](ten.md) gives at least B(n) bits before density. Equivalently there are 8n planes of 256 letters with at most n top planes. A prescribed top costs two bits and a prescribed lower three, allowing one third of a bit per touched word for an unprescribed top by the five possible lifts. This bound applies to the simultaneous graph of prescribed slots even if determining that graph uses the unselected digits of the same words. Extending the conditional law of D alone to its grid costs q^(1024δ) times at most (2³²/q)^(25·2048). The two signs, m≤256 and the all-zero case fit the displayed margin for a per-tile mass below 2⁻³⁴³. Nothing in this count conditions the native readings on the later opening or the values of the earlier T₁ observations.

## Several readings and a small deficiency

There is a useful extension of the Fourier step itself. Fix a single raw target row and k of its bands. On a uniform affine leaf as in onefresh.md, hold all T₁ readings of that row outside the chosen donors, and all setup cells in **each** of the k bands at the positions of the donors. Take n whole, visible field words across the donors. Freeze all other words. Suppose these n words together have an affine image of scalar codimension at most d on that leaf. All adaptive tests must concern the earlier leaf. Each output must use the same complete list of n words and all their digit positions. Then the mean total variation for the k outputs, retaining the leaf, on the qualifying submeasure is bounded by

    2^(2048k + 24d − 4.657n/4).

Use a single fixed list of donors in this statement. For a choice among several lists sum the respective estimates, or bound the selection separately. The estimate gives at least 144k bits with n=2048k and d≤8k. This is a rank tolerance. It does not assert feasibility of the freezes for every k.

Indeed, fix a nonzero output character. Given the donor words, the remaining summands give a zero character average or a phase linear in those words up to a constant. Write F(a) for the normalized full-grid Fourier coefficient of the digit phase at linear modulation a, where the full grid here is the **exact field** of q choices per word. A uniform affine subspace of codimension d′≤d averages to a sum of q^d′ such coefficients with unit phases, by character orthogonality. Its absolute value is at most q^(3d/4)(Σₐ|F(a)|⁴)^(1/4).

To bound the expected fourth sum drop restrictions and use the unconditional setup distribution. Expanding the fourth power and averaging over the setup slots in any one band with a nonzero component forces equality of the two pair sums of **every** raw digit. In each small cell the difference of the two packed sums has entries bounded by 60, so vanishing on even one small sign forces it to vanish by 2·60²<q. Packing is invertible. The per-word fourth sum is thus at most q(2³²/q)⁴ c(16)⁸ < 2^(−4.657), with c as in onefresh.md. The bound multiplies over all n words. Cauchy on leaves and Parseval on the output give the displayed claim. It still holds with correlations between the unselected T₁ products. Earlier observations must leave the stated affine law and the setup-slot average must be taken before selection or with a valid domination factor.
