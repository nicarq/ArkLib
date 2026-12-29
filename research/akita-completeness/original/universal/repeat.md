# L3 with periodic T₁ copies

> **Column layout review.** The L3 inference using all three planes of one response pair in one column is withdrawn. [The address calculation](../columns.md) gives the corrected placement. The individual pair estimates and setup rank calculations can still be used with their own hypotheses.

This estimate allows four-way reuse of every T₁ donor, in the original observation order. Readings held fixed and hypotheses needed are stated explicitly. The low planes require no shape or norm conditions on the other contributions. The high plane and opening still need coverage.

## Conditions and price

Take a T₁ comparison as in rank/donor.md, with its own exceptional mass ε and comparison density ρ₁. At the step where the image digits have been replaced by independent balanced digits, require the following arrangement conditional on the already held data and on a prospective L2 proposal.

* All X₂ cells outside the specified copies are fixed. This includes the suffix. The selection density for L2 is dealt with separately.
* There are 128 independent families of digits indexed by u=0,…,127. For j≡u modulo 128, the response pair at p=j,j+512 may depend on family u, and on no other family. Its two sides have disjoint donor digits. Each side is a fixed translation plus the negacyclic actions of at least five L2 masks on separate packed cells of fresh uniform raw digits from −8,…,7. Arbitrary dependence across the four pairs at j=u,u+128,u+256,u+384 is allowed. Assign five contributing cells per side before seeing the digits. Conditional on the remaining cells of that side, use the five-mask test below.
* In the notation of l3/earlier.md let Wₚ be the two low-plane energy of a single cell. Require its conditional mean ≤μ and its conditional variance ≤V under the five-cell comparison for every fixed offset. It suffices to use the tests of masks5.py. Their outcome depends only on the proposed masks in each set of five. It does not depend on the offset or the T₁ digit families.

On the original history require full pre-T₂ image projection on groups of g consecutive columns starting at zero, g=32,64,128. Require oⱼ+Hⱼ≤A at j<240, Hⱼ≤B at j≥240. These last assumptions are only imposed on the event being bounded. They need not be fixed by the T₁ comparison.

Let p be an upper bound on the mass of a designated mask grade under the fresh L2 proposal, before the passing check. The grade must imply the moment tests. For one fixed comparison and a disjoint list of such grades, the joint probability of reaching L3, meeting all conditions including membership in the list and exhausting is at most

    ε + 1.001 (2⁻¹⁴⁸ + 512·2⁻¹⁶⁰)
      + 1.01·1.001·ρ₁ Σ_grades p·2^(−b) + .975^4096.

Use b returned by repeat.py for the chosen grade. The upper bound also works with ρ₁ covering only the grid density and a separate preliminary comparison density multiplied in. For example, with ε≤2⁻¹⁵², ρ₁≤1.01, one grade and b≥141, this is below 2⁻¹⁴⁰. It does not bound the probability of failing the conditions. Separate budgets must cover histories that do not satisfy the tests. The permitted tilts, T₂ group widths and caps for a grade are fixed before seeing T₁ digit values. Mask-dependent choices are allowed provided their defining information survives the comparison and the original T₂ tests are made with that choice.

## Geometry in the exact repeated case

Suppose all native blocks are identical. Each T₀ image is identical as the setup is common. In X₁ the consecutive fully image-fed blocks r=66,…,108 begin at positions differing by 256 big slots in a sequence of period 11. Hence their T₁ values coincide for r differing by 11. The associated subset of X₂ consists of ordinary slots

    15808 + 128r + l,    r=66,…,108,   0≤l<128.

The L2 physical column p is the residue modulo 1024. In one pair j,j+512 the value l is fixed by j modulo 128. The r's on one side lie in one residue class modulo 8, and together the two classes form one class modulo 4. There are five or six occurrences per side. In 43 consecutive indices such a combined class has at most 11 entries and each element has a different residue modulo 11. In particular the two sides never share a digit. Over all 128 choices of l, a full comparison grid on the eleven products makes the families independent. This uses digit independence after the grid replacement, since different l can refer to different planes of one field word. A sufficient input for the argument is the joint law of these eleven products with every other X₂ entry held fixed, including T₁ values from partially filled and non-image rows. Marginal freeness on one side or on each individual pair is insufficient. The argument also works when the indices feed a different arrangement satisfying the explicit independence conditions above.

## Convex comparisons across periods

As in l3/earlier.md put nⱼ=4 on [80,240) and 5 elsewhere, rⱼ=A on [0,240) and B elsewhere, adding 224 on [80,272). For a chosen tilt a use the same Fⱼ and its increasing convex spline upper bound fⱼ from propagate.py. Each fⱼ is continuously differentiable with nondecreasing nonnegative second derivative away from knots. On the actual T₂ leaf the spectrum and cutoff errors are those already displayed. For the rest, Markov and Hölder on the T₂ groups give

    1.001 · 2^(−.975ag) ∏ⱼ fⱼ(Wⱼ+Wⱼ₊₅₁₂).

At this point discard the rank and H and opening indicators. Dominate the selected L2 passing proposal by the fresh law times 1.01 as in l3/earlier.md, retaining its designated grade. Use the T₁ comparison. The formula now factors across u on the grid, conditional on the masks and fixed data. All low-plane formulas extend to arbitrary response integers as in earlier.md. There is no requirement to condition that grid on a passing draw.

For one cell let Y=min(W,20636). Its mean is at most μ and its variance is at most V since clipping is a contraction, using the two-independent-copies formula for variance. Move Y toward 20636 by a fixed fraction to achieve mean exactly μ. This increases Y pointwise and cannot increase variance. The quadratic tangent argument of earlier.md now applies with parameters μ,V around this mean. The surplus above the clipping threshold is covered by its all-even law using one of the five masks. Thus for every increasing convex test h with nondecreasing second derivative the single-cell comparison of propagate.py holds. This argument also works if the stated variance bound was only around the actual mean. The comparison is uniform in the offsets. Integrate both sides of a pair using independent donor letters, obtaining the law W* given by distribution(mu,var) for the sum of two cells, with the same comparison class.

Fix one u and index its four roles by i. Write Xᵢ for the actual paired low energies and fᵢ for their splines. Then

    ∏ᵢ fᵢ(Xᵢ) ≤ ∏ᵢ fᵢ(0) + Σᵢ hᵢ(Xᵢ),
    hᵢ(x) = ∫₀ˣ fᵢ′(t) ∏_{k≠i} fₖ(t) dt.

Indeed differentiate the product with arguments min(t,Xᵢ), integrate, and increase each un-differentiated factor to fₖ(t). Each hᵢ belongs to the comparison class. Its second derivative consists of sums of products of nonnegative nondecreasing functions from f, f′ and f″. Consequently the upper expectation is at most E∏ᵢ fᵢ(W*), since the right side recombines by the ordinary product rule at a common argument. This permits any correlation of the four roles. Multiplying over u gives the checked expression. This step also avoids the larger bound obtained by separately taking fourth moments of the individual roles.

The parameters (n,r) of the four splines are constant on each of [0,16), [16,80), [80,112), [112,128). repeat.py uses the earlier integer spline values, multiplies the four at one atom, sums with integer frequencies and multiplies the four resulting ratios with their multiplicities. It rounds the final logarithm up to integer bits and the available exponent down. Run [repeat.py](repeat.py) from this directory. For μ=10700 and g=64, a=7/2, the results include

    A       B       V = 550k   650k   800k   1000k   1500k   2000k   3000k
    6250    1000          150    146    141     132     108      81      24
    5800     800          156    153    148     142     121      99      50
    5500     500          160    158    154     149     132     112      70

## A test on just five masks

Use the normalized Fourier conventions, G=.993612 and f=d₀²+d₁²−43 of l3/earlier.md. Let vᵢ be the integer vector of the linear form for output i on the 640 raw digits, using the transpose of packing after the transpose of the mask, with entries of absolute value ≤2. Put eᵢ=‖vᵢ‖². For centered digits the characteristic factor at frequency t is

    ψ(t) = (1/16) Σ_{l=0}^{15} cos(2πt(l−7.5)/256).

The deterministic centering phase is common to both joint and product characteristics. The script verifies ψ(t)≥g^(t²) with g=.99348 for |t|≤4, and |ψ(t)|≤G^(t²) for |t|≤12. For all t one has |ψ(t)|≤G^min(dist(t,256ℤ)²,64). Constants Aₖ,Bₖ in masks5.py majorize the absolute Fourier coefficients of f,f² respectively at frequencies 0 through 6. The total absolute sums are ≤112 and ≤8460.

For the marginal mean of f and second moment of f use harmonics 1≤|k|≤6 at cost G^(k² eᵢ), add the constant coefficient, and charge the remaining absolute sum times G^(49hᵢ) where hᵢ counts positions of vᵢ of absolute value one. The mean starts at 9632 for W. The second moments of f upper bound the diagonal variances. Weights are the packing weights of earlier.md.

For a covariance of two outputs i,j put s=⟨vᵢ,vⱼ⟩. Let u be the number of positions with absolute value one on i and zero on j, and t the reverse count. For positive k,l≤6 write D=k²eᵢ+l²eⱼ and J=D±2kls. A joint characteristic with these signed frequencies has modulus at most

    G^max(k²u+l²t, floor(16J/max(16,(k+l)²))).

The first term counts isolated positions. For the second, each raw frequency has magnitude at most 2(k+l)≤24 and capped square at least its square times min(1,16/(k+l)²). The product of the individual characteristics costs G^D. Add both bounds for their absolute difference except when k=l=1. In that case the centered joint and product terms are real nonnegative, in [g^J,G^J] and [g^D,G^D] respectively. Bound the difference by max(G^J−g^D,G^D−g^J). Sum with the Fourier amplitudes and both sign multiplicities. For pairs with either absolute frequency ≥7 the absolute difference costs at most 2(G^(49u)+G^(49t)), multiplied by 112² for the summed amplitudes. All bounds are uniform in the translation of either output. Weight these covariances, count each distinct pair twice and add the diagonal bound. Every exponential and trigonometric estimate in masks5.py uses integer or rational arithmetic with upward or downward bounds in the required direction.

The four printed examples from a fixed pseudo-random sequence only test feasibility of the moment criteria. They are unselected prospective colex masks. They provide no estimate of the mass failing the tests under the real law.
