# The ninth T₃ row at arbitrary F under a weak lift

[The full estimate](allseed.md) removes the modified first test on the weak lift. It uses the V comparison below with the new allocation in [noM.md](../terminal/noM.md).

Use the five-donor layout of imagehash.md at the original first-success law. No structural test on F and no Test 2 of smallgamma.md are needed. This result uses **one modified first test** and the remaining assumptions of the no-B₃ row of the paired estimate, including the two matrix bounds. The modified first test is unpriced. On the weak lift use the 8.48 line at λ=0 of linearphase.md, with all its exclusions. Add at most **.72 nats** in the final exponential price at each numerical step, outside the factor t/.096. The common extra exclusions are below 2⁻¹⁴⁰ in addition to those of the cited comparisons. The numbers below use the blank C₁ excess score, not an arbitrary setup-dependent perturbation of the trace. Run keep9more.py and tilt9.py.

Write Y₉ for the packed row 9 of X₃. It is the expansion of T₂[162:226], consisting solely of products of X₂ rows 16 through 22. Write V for the eight ordinary-ring T₃ outputs from Y₉ and x for their total physical digit energy. Crucially, at fixed input and returned root proposal, Y₉ and V are functions of the first **640 big slots alone**. Indeed these X₂ rows use only T₁[4:61], the product of a fixed multiplier with the first 256 slots. There is no dependence on T₀, L1 or later points and masks in these functions.

## Through the 45-product comparison

Use keep9.md, adding the eight reduced products V to the held equations. At fixed F readings and Y₉ these are complete equations with fixed multipliers at width 128, including in the shortening argument. In keep9more.py take d=6651 instead of 5627. The early and late counts still work except for the rank-one anchor, as follows.

In the rank-one case there are at least 64 scalar pivots from distinct big slots as in keep9.md. Outside the mask exception below, each such slot has an available pivotal input letter among its eight chunks which is neither the top (ordinal 10) nor ordinal 9. To see it, the one-slot functional from a rank-one Hankel matrix is evaluation at a field element α or the last-coefficient test at infinity, up to scaling. Compose this with reduced multiplication by the expanded mask m at anchor 66. For finite α write the resulting coefficient at position j as wⱼ. For j from 0 to 2046,

    wⱼ₊₁ = αwⱼ − (1+α²⁰⁴⁸)m₂₀₄₇₋ⱼ.

The factor is nonzero by the big-ring degrees. For infinity use wⱼ=m₂₀₄₇₋ⱼ. Every occupied mask site other than the eight multiples of 256 thus gives a nonzero coefficient in its reflected 256-word chunk. If three chunks are occupied away from those boundaries, choose one of their three reflected chunks at which the original letter has ordinal ≤8. In any one big slot the eight chunk ordinals are consecutive modulo eleven. Any nonzero coefficient of this one-slot functional spans the same rank-one column space. Column choices may therefore vary by slot. The mask exception has proposal mass at most binom(8,2) binom(38,31) 2⁻⁹⁸ since the 31 nonzero sites would lie in two chunks or the eight boundary sites. This uses the actual support prefix by domination, with no conditioning on later stopping.

Expose the ordinal-9 letters at all grid words containing chosen pivots. When this letter is nonzero the sign determining the top lift is known. When it vanishes, enumerate the at most five possible top values at a penalty 5/4 as in extraction.md. Since the zero probability is 1/8, this costs at most 33/32 per such word on average, with at most one word per pivot needed. All other nonpivot low letters can be fixed. Every affected word has independent low letters on the 32-bit grid, and multiple pivots on a common word only decrease the penalty. Thus pay at most (33/256)^64 for a fixed rank-one matrix. Use the original coarser bound on the mask exception multiplied by its probability. Rank ≥2 and the other stages are unchanged with the enlarged scalar cost. The comparison failure costs <2⁻¹⁴¹ including the earlier estimate as in keep9.md. In particular the 45 products may be integrated with all remaining X₂ entries, Y₉ and V retained. The argument does not keep the whole long setup prefix during this comparison.

## Earlier rank test and location of the tilt

In Test 1 of smallgamma.md append the eight V maps to H, at multiplier Y₉. The test now uses X₂ and Y₉, with no remaining T₂ values. In its rank proof keep Y₉ on the comparison by keep9.md. The directions, pivot costs and every other detail of Test 1 are unchanged. The determination of the added direction maps uses no U after the coefficients Y₉ are given. On the actual histories the implication now permits the 48 Z outputs to be integrated with V retained. Drop the test indicators after use. This leaves just exp(sx) from these eight readings, instead of their independent grid allowance. There is no change to the opening, five-donor or binary integrations. The modified rank indicators and x are fixed through those integrations.

In the paired Cauchy inequality transfer this factor entirely to the branch using the actual exterior, at exp(2sx). The M-only branch does not need x. Denote the quadratic tilt in units per million by t and let θ=.096. At the trace interpolation to θ include exp(2sθx/t) in that exterior expectation. Split off the T₂ image energy with weight .12 as in linearphase.md. Put the entire extra factor into the response branch of weight a=.88. The required additional weight there is

    L = exp(rx),     r=2sθ/(at) ≤ .000224,

because t/10⁶≥s/1024. Use the true submeasure at every transfer. In particular no origin or M law independent of this tilt is used.

At the L2 opening comparison x is fixed since there is no dependence on its point. Keep L through the 45-product replacement just proved. For subsequent Hölder inequalities within the response branch take L as part of the measure, unchanged in each factor. All fixed-exterior calculations of linearphase.md still hold. In the final prior averages every upper bound now costs at most the former bound times E L over the unrestricted original prefix. Here is the justification for the two averages.

* For the phase integral integrate the extra Y letters exactly as there. Apply lowgrid.md after dropping the unneeded restrictions. In that estimate keep the entire first 640 big slots, via the B₀ correction of universal/response.md instead of the shorter prefix. T₀ remains independent of this prefix and D₀, with the substituted B₀ independent as well. The real root upper quotient is still avoided. Thus the small-grid comparison and all phase charges hold with this prefix weight. All auxiliary deterministic prices have the same weight.
* For the high integral use the bin prices of generaltrace.md on the original earlier marginal. The C cells are retained by the 45-product comparison. In the low and middle Z₁ price take the prospective L1 masks and drop the other mask characteristics in modulus. The remaining functions of T₀ alone are independent of L by the root lift. The O₁ price is uniform at fixed X₁ and independent of the selected L1 mask, and the high Z₁ moment is uniform at fixed X₁ on its energy test. The five raw T₁ energy caps in these bins are applied on their original event. Thus even the bin bounds by 2 exp(−k) or by one have the same multiplier E L. Their original discarded masses are charged before exponential steps, never on the tilted law.

The internal Hölder powers sum to one. Consequently the extra exterior trace factor after interpolation and the paired square root is at most (E L)^(at/(2θ)). This explains why no D₀ loss, high T₂ rank test, conditional low-product law at fixed V or additional charge on the T₂ lists is needed.

## Prefix average with arbitrary dependencies among the seven rows

We bound E L on the uniform setup marginal. First expose U, the first 256 big slots. If any X₂ row among 16 through 21 is structurally active, take the four independent high T₂ bands 6,…,9. Fix all other high bands. In each selected band the vector of the six products in rows 16 through 21 is uniform on a subspace W, the same subspace each time, by the linear map of that band. X₂ row 22 has no products on those bands in Y₉. No other T₂ readings are retained. One chosen active row is nonzero except with probability ≤q⁻¹⁰²⁴ by grouped.md. Accordingly the sum d of the dimensions of W on the two small CRT signs is ≥2 outside this exception, by the short unit property.

The possible W of given d number at most 36·2^(3072d). On each sign take a basis from the columns of its defining six-row matrix. A column before sign projection consists of six packed logical radix-16 cells, each with at most 2⁵¹² choices. The crude 36 covers the possible positive rank pairs. Dependencies between the signs never enlarge this count. For a fixed such W let y range over independent W values in the four bands. Denote by V'(U,y) the contribution to V from just those selected high products. For every nontrivial additive character χ on the eight outputs,

    E_U |E_y χ(V'(U,y))|² = |W|⁻⁴ = q^(−256d).

Indeed two different input tuples give distinct digit arrays at distinct offsets within Y₉. A nonzero difference of one packed short cell is a unit on both signs. At that offset in a T₃ band with nonzero character component, a single independent setup cell makes the character average zero. This uses an unrestricted U and a **fixed** hypothetical subspace, not a seed independent of the actual W(U). For the actual subspace take the maximum over the finite list and bound its squared mean by the sum just displayed. All other digits, even those from products computed with U, contribute only a unit phase. The script gives mean modulus below 2⁻⁴⁰⁰⁰ per possible d, plus the negligible zero-row probability.

If only X₂ row 22 is active, take bands 4 and 5. The two products are independent uniform ordinary ring elements given U outside the same accidental-zero exception. There is just one possible full subspace. The identical argument gives mean modulus ≤q⁻¹²⁸. If the whole of Y₉ is structurally zero its energy contributes nothing and the grid upper bound is immediate. These calculations are for fixed returned root data and unrestricted prefixes. There is no conditional independence assertion on successful histories.

## Exponential cost

Use the polynomial upper bound of sixhash.md with n=448 and r≤.000224. Its Wiener norm is below 2²⁶⁰⁰. Thus the nonconstant terms together cost <2⁻¹³⁰⁰ by the preceding bounds, including the exceptional prefix probability. Extend the zero-frequency price to the uniform grid by nonnegative domination. The Taylor tail term costs ≤2⁻⁴⁰ times its grid exponential moment. Write M(v) for the independent grid exponential moment of a single T₃ product. Then

    E L ≤ η^1024 M(r)^8 (1+2⁻³⁹).

The original eight-product allowance was η^1024 M(s)^8. The extra log after interpolation is at most

    8 [s log M(.000224)/.000224 − log M(s)] + 10⁻⁸,

since at/(2θ)=s/r≤1 and log M(v)/v is nondecreasing. The script checks each of the listed s values, including both grades at step 60. The largest upper bound is below .716. No new form of the response, selection, or verifier is used.
