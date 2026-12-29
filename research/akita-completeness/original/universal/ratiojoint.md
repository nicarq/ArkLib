# One earlier measurement and three spaced late products

Use the original setup and hypotheses of [globaltriple](globaltriple.md), including its complete active packets. Allow one retained fixed earlier measurement E and denote its product by T. Let U,V,W be the spaced output grids of the late rows A,B,C, respectively. For nonnegative functions on these four separate outputs, a common submeasure ν losing less than 2⁻¹⁵⁸ satisfies

    ∫ f₀(T) f₁(U) f₂(V) f₃(W) dν
       ≤ ∏ᵢ E fᵢ  +  2⁻¹⁶⁵ ∏ᵢ ‖fᵢ‖₂.                              (1)

The reference laws in the means and norms are the original marginal of T and independent uniform field words on the three spaced grids. The loss includes all 96 comparisons and all 66 earlier choices in globaltriple, including omission. The same submeasure works for all the separate functions. A field-grid estimate can be extended to independent 32-bit grids for a uniform T and the late outputs by the factor η^(D+9c)<1.001. Later passage indicators can be dropped for nonnegative tests.

The result for functions of separate outputs adds an L² term in the two-dimensional case left open by globaltriple. No statistical distance claim in that case is needed here. The proof uses [linecomplete](linecomplete.md), [tiledcopy](tiledcopy.md) and their prerequisites. See [ratiojoint.py](ratiojoint.py) for the finite checks.

## Reduction to a coefficient line

The fixed-line corollary of globaltriple already gives the product comparison without an L² term outside its remaining case. In that case choose a seven-column window J and one comparison sign before setup. All three J packets are active and their readings are X,Y,Z, with X uniform and Y,Z its fixed unit multiples. All packets touching positions 1 through 254 lie on both signs in the respective one-dimensional spans of these packets. The span N of all touching native rows is supported within positions 0 through 255, as is E, and E is independent modulo N on both signs. On the comparison sign the restriction

    M = (N + span(E))[J]

has dimension two. The same letters A,B,C denote the three digit rows on J when restricted there.

Discard failure of any pair of A,B,C to be independent modulo M on J. Each row individually avoids M outside a single-packet exception. A failure then gives a nonzero-slope relation with stack rank at most three. Restrict to the first six columns and apply [sixcolumns](sixcolumns.md). The checker verifies its projected bounds at the actual absolute slot ranges, including slots 2 through 7 and 4 through 9 for B,C.

We will ensure that A,B,C are independent modulo the whole N on the comparison sign, off a small additional exception. If N[J] is a line, this follows by [linecomplete](linecomplete.md) on J, since the pair tests exclude any dependence with a missing row. If N[J] has dimension two, use the boundary argument below.

Fix all touching native readings. The late multipliers are now fixed. On the good fibers every late pair is independent modulo N and E on the comparison sign. Given T each pair of spaced outputs is uniform independent, by the projection argument in spacedtriple. The law of T is unchanged because E is independent modulo N on both signs. Expand each late function about its uniform mean. All terms with just one or two centered late factors vanish. The constant contribution is bounded by the product of the four means.

For the remaining term expand in additive characters with normalized Fourier coefficients. On the comparison sign identify characters by scalar coefficients using the field trace pairing, with the same identification for each product. A character of one spaced grid is a linear functional supported on groups with distinct indices modulo four. Its restriction to one sign determines the character uniquely, because the projection of that sign onto the selected words is surjective. In particular each centered late frequency gives a nonzero comparison-sign coefficient.

The affine setup law conditional on the native readings annihilates a frequency tuple unless on each sign the corresponding combination of E,A,B,C belongs to N. On the comparison sign the nonzero coefficients thus lie on a single line

    ξ₀ E + ξ₁ A + ξ₂ B + ξ₃ C ∈ N,      ξ₀ξ₁ξ₂ξ₃ ≠ 0.                (2)

Indeed the three late rows are independent modulo N, so the space of relations has dimension at most one and ξ₀ cannot vanish. For any comparison-sign tuple there is at most one remaining choice of frequencies. The late frequencies are determined by injectivity, and on the opposite sign the coefficient at E is then unique by independence modulo N. This argument does not require the late rank on that opposite sign.

Let Fᵢ(y) be the root sum of squared Fourier magnitudes over frequencies restricting to sign coefficient y, for the earlier function and the three centered late functions. For each output, the counting ℓ² norm of Fᵢ is at most the reference L² norm of fᵢ by Parseval. For a chosen nonzero direction of (2) the absolute conditional contribution is at most

    Σ_{t≠0} ∏ᵢ Fᵢ(tξᵢ).

The direction is random through the native readings. Directions with missing coefficients contribute zero. Write pᵢⱼ(r) for the unnormalized probability of the good fibers with (2) and ξᵢ/ξⱼ=r. Two bounds follow, each multiplying the product of the four L² norms.

* For any split into pairs ij and kl the factor is at most √(max pᵢⱼ · max pₖₗ). Apply Cauchy jointly in the native readings and t, grouping the two pairs. A fixed pair of nonzero frequencies requires its ratio and determines the scalar t once the direction is given.
* For any pair ij the factor is at most ‖pᵢⱼ‖₂. On each line apply Cauchy to the two complementary factors in t, leaving max_{t≠0} Fᵢ(rt)Fⱼ(t). Sum over r by Cauchy and use

      Σ_{r≠0} max_{t≠0} Fᵢ(rt)² Fⱼ(t)²
        ≤ Σ_{r,t≠0} Fᵢ(rt)² Fⱼ(t)² ≤ ‖Fᵢ‖₂² ‖Fⱼ‖₂².

## Boundary case

Suppose N[J] already has dimension two. For every fixed scalar r, including zero, the event

    A + β B + γ C + r E ∈ N,       βγ ≠ 0

on the pair-good fibers costs below 2⁻⁵³⁰⁰. The interior packets span one native direction. Every further native direction must be supplied by a single-slot packet at 0 or 255. At most one such packet occurs at either endpoint because the phases are distinct. No such fresh packet occurs in J. Let n=dim N on the comparison sign, so 2≤n≤3.

Given all interior readings and r, the equation on J determines β and γ by independence of B,C modulo M. Its right side as a member of N has at most n−2 unknown coefficients left. If n=2 choose a boundary packet fresh on this sign over the interior. The fixed right side then prescribes the slot at that endpoint. If n=3 both endpoints are fresh in succession. The remaining one-dimensional ambiguity is a row of N vanishing on J. If this row is nonzero at an endpoint, expose that endpoint first, solving the ambiguity there, then predict the second endpoint. If it vanishes at both, predict either endpoint directly. All other terms in the predicted column are known from interior packets.

Given the older readings and the other sign of the new packet, a fresh sign is uniform. The slot contains at least 7c low digits in at most two adjacent groups, with distinct residues modulo four. Their underlying words are jointly uniform because a single sign projects onto these groups. Short injectivity on the tested sign therefore bounds the prediction by ηᴰ / 8^(7c)<2⁻⁵³⁰⁰. The zero ratio exclusion ensures independence modulo N as promised above. For nonzero ratios the atom bound implies ‖p₀₁‖₂≤2⁻²⁶⁵⁰ by total mass at most one.

## Two direct prediction bounds when N restricts to a line

Fix w spanning N[J]. Then w and the restriction of E are a basis of M. The local relation on J has the form

    ξ₀ E + ξ₁ A + ξ₂ B + ξ₃ C ∈ span(w).

Consider the predictions on three or four columns H in linecomplete. Write j for the target column, K=H∖{j}, and i for the target digit row among A,B,C. Use the same raw cost g, digit price p and rank gain u. For any such prediction put its integer saving at pu−g. Include zero as an available saving.

* Class I uses exactly the eligibility and pivot test of linecomplete for w. Fix ξ₀/ξᵢ, with the late indices numbered 1,2,3. This translates only the target row by the corresponding fixed multiple of E. Given the other slots the target is predicted with price ηᶜ 2^(g−pu). The required pivot independence involves just the other two rows and w. Its exception can be removed once, independently of the value of the ratio.
* Class II further requires column j of M spanned by the other columns on H. Fix a nonzero ratio between any two of the late coefficients. The combination of these two rows with this ratio is proportional modulo M to the third row, with nonzero slope. The restriction M[K] has rank at most |K|−1, including when H has size three since w then vanishes on H. Exclude the third row belonging to M[K], a single-packet test independent of the ratio. Now the fixed combination and the third row each increase the fixed rank on K. The other slots determine the target slot on either side. Indeed use the known side plus M on K to solve a column expression for j. On the relation it works on the other side too. If the missing slot occurs in the combination, its coefficient is nonzero and its partner is known. The same price ηᶜ 2^(g−pu) follows.

Let a,b be the maximum savings for classes I,II over all tests and fixed group exposures. Then 0≤b≤a. If a+b≥332 use a maximizing class I test for E paired with its target, and a maximizing class II test for the two complementary late rows. If the latter saving is zero use the trivial atom bound one. By the first Fourier bound the factor is at most ηᶜ2⁻¹⁶⁶<2⁻¹⁶⁵. Only these chosen tests need preliminary exclusions.

## When the direct savings are small

Otherwise a+b≤331, and one of the following pairs bounds a,b componentwise.

| a upper bound | b upper bound |
|---:|---:|
| 236 | 166 |
| 296 | 95 |
| 320 | 35 |
| 332 | 11 |

Use the respective upper bounds in place of 178 in (3) of linecomplete. The upper bounds on raw ranks now follow directly from the definitions of a,b, without any probabilistic test. Apply the same shift growth (2) in that note on the same three seven-group seeds and G. If any seven-group seed has rank above 7c the pattern is impossible in this band.

Use F=X₀₁₂,Z₃₄₅ and G=F∪Y₁₂₃₄ as in linecomplete. With h the resulting lower bound on h(G), put d=h−6c. Write s and t for the upper bounds on the gains of Y₁ and Y₄ respectively over G without that group. The checker enumerates fixed column patterns of M. A zero is a zero column, 1 denotes a nonzero column with w entry zero, and the remaining projective directions are numbered from 2 in order of first appearance. Two different nonzero directions must occur. This gives 16,752 patterns. For each band and pattern the checker verifies a direct contradiction or one of the following conditions. Strings such as 012 denote column sets.

| Case | Restriction on w | Required saving |
|---|---|---|
| Left triple | zero on 012 | 17(d−t)≥5000 |
| Right triple | zero on 345 | 27(d−t)−16c≥2800 |
| One marker | sole nonzero entry on 0123 is 0, 1 or 2 | respectively 12(d−s), 8d or 11d at least 2800 |
| Two markers | at least two nonzero entries on 0123 | 32d−15c−20t≥6800 |

The names of the first two cases specify the corresponding three-column tests in tiledcopy and linecomplete. The final two cases use the four-column test in tiledcopy.

## Bounding the sum of squared ratio probabilities

For the left triple take the ratio ξ₀/ξ₃, corresponding to C. For the other three cases take ξ₀/ξ₁, corresponding to A. The E translate is thus always on the row omitted from the final two-row prediction. After the preliminary independence test of the indicated copy argument, assign each successful local sample its ratio. This is well defined. The three late rows are independent modulo w on J, so the expansion of E modulo w in those rows, when it exists, is unique. Use the unrestricted uniform X marginal, with failures given no label. These masses dominate the good global submasses p componentwise.

Take the two shifted copies of the corresponding proof. Restrict to joint successes with both the same ratio and the same missing top label, if any. For each fixed ratio the Cauchy lower bound in tiledcopy applies to its success mass. Summing gives a joint probability at least ‖p‖₂²/Λ, with Λ=(133/128)ᶜ for the left triple, one for the right triple and (13/8)ᶜ for the four-column test. Only the top labels enter this denominator.

On this joint event the fixed translate of the omitted row is identical across copies. Consequently the difference U of the B slots lies in exactly the same span as in the original copy proof. For the left triple it belongs to span(A,B) and for the right triple to span(B,C). In the other two cases it belongs to span(w,B,C). These statements no longer involve the ratio. Thus all non-tie upper bounds apply once to the entire joint event, with no union over ratio values. The corresponding ties are bounded as follows.

* For the left triple U=0 saves at least 17(d−t) on the uniform kernel by the three covered groups, of prices 17,32,21. For the right triple U=0 saves at least 27(d−t)−16c by linecomplete. Apply the same densities as in the original tests.
* For one marker, U∈span(w) forces the other three slots unchanged. With marker 0 the last three raw groups retain at least 12 bits on rank at least d−s. With marker 1 the missing eight digits in Y₂ leave its low two digits and top, so every group retains at least eight bits. With marker 2 the missing Y₂ top and seven low digits of Y₃ still leave at least eleven bits per group.
* For two markers, fix the sign scalar λ with U=λw. This determines each short digit difference array uniquely when it exists. Short injectivity here holds on differences because the sum-of-squares bound of dualpair still applies to differences of differences bounded by 14. At fixed first sample this specifies the new B slots, saving at least 32d−15c−20t on a uniform kernel shift. Before summing this bound over λ retain the requirement that the base digits on any two nonzero marker slots admit their prescribed differences.

For the last count, a lower-digit difference e admits fraction (8−|e|)/8. A top difference e admits at most min(1,(5−|e|)/4) conditionally on the lower digits. Over the enlarged grid these bounds multiply with density at most ηᴰ, even for words represented in both slots. For either slot the map from admissible λ to its short differences is injective. The sum over λ of the squared products of digit factors for that slot is therefore at most (43/8)ᴰ, by summing independently over all differences. Indeed the lower-factor squares sum to 43/8 and the top-factor squares sum to less. Cauchy on the two slots bounds the sum of the products by (43/8)ᴰ. The shift density 8ᶜ is paid just once. Thus the last tie costs at most

    η^(2D) 8ᶜ (43/8)ᴰ 2⁻⁶⁸⁰⁰.

The checker verifies Λ times the joint price below 2⁻³⁵⁶ in all cases, giving ‖p‖₂<2⁻¹⁷⁸. The second Fourier bound completes the residual estimate.

## One common submeasure

For each residual comparison perform just its selected preliminary removals on the native readings. Each pair on J needs the six-column bound plus two single-row tests. One fixed-line removal, two preliminary pivot bounds and one boundary test suffice besides these. The checker adds these losses for 66·96 comparisons to the 2⁻¹⁵⁹ from globaltriple. For a single comparison first integrate given its own good native readings, so the conditional affine setup law used in the Fourier argument is preserved. The common submeasure takes the intersection of those restrictions together with the earlier trimming. Since the original product test is nonnegative this final further restriction only decreases its integral. This proves (1).
