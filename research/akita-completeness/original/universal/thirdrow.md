# Retaining three fixed observations at phase one or two

In the setting of [dualpair](dualpair.md) take phase distance d equal to one or two. Up to three further fixed big equations per sign may be retained, with one list per pair specified before setup. The comparison is with the original joint law of these equations times the two independent uniform products. The common exceptional mass is below 2^−168. The new step is to predict the target row modulo the fixed space before the two opposite predictions.

Include all three equations in the fixed space. The outward rank scan now gives rank at most r+4 on the overlap, still smaller than its length 11−d in the fresh packet case. Thus on the nonzero-slope relation one can again use a uniform packet x and its fixed unit multiple y. The rank bound is at most five. If the fixed space has rank five there, the first row belongs to it. Five slot pivots and four complete raw groups cost at most 8^(5D) q^(−4c)<2^−2047. A larger rank is impossible. Write W for the restricted fixed space, now of dimension at most four. Let E denote the local relation that the two digit rows are proportional modulo W by a nonzero scalar. It suffices to work with this event on the original unrestricted x marginal.

## Predicting a coset on six columns

Use either row Y as target and call the opposite row Z. Take any six columns H. Give the full raw words of some groups of Z and label the remaining chunks needed for Z on H. Only choices with at most three labelled chunks of c=256 digits each are used. The raw observation F is linear before taking digits. There are at most N=2^(9c) labels.

Take two independent copies given F. In target raw coordinates they are z and z+δ with z uniform on the whole big ring independently of δ. Indeed the map between the raw packets is a fixed unit, and δ is uniform on the kernel of F. This averaging does not fix the labels. Write U for the difference of their digit rows on H and W_H for the restriction to H. If both copies satisfy E and have the same label, their target rows belong to W_H plus the same line spanned by Z on H. If their cosets modulo W_H differ then

    Y[H] ∈ W_H + span(U).

The latter event costs at most

    6 · (4 (5η/4)² 2^−14)^c,     η=2^32/q.

Indeed the displayed space has dimension at most five. Some slot of Y is determined by the other slots and U. Take the union over which slot, choosing a linear reconstruction whenever the column in the matrix of W_H and U is spanned by the others. Give δ and all base digits except the lower digits in the chosen slot. This hides at least seven lower chunks in at most two groups. For each touched scalar word one bit fixes the field wrap in adding δ to the centered base word. Given that bit, each hidden base digit needs just one bit to specify its outgoing carry. At known digits the outgoing carry is then determined. This supplies the whole difference row, since the digit difference at a place is specified by the addend and the incoming and outgoing carries. Short injectivity recovers the missing slot. On the base marginal use ten uniform lower digits and five unrestricted top choices per touched word at density 5η/4. The factor four pays for at most two wraps per scalar position, and each hidden lower digit saves two bits. These bounds hold uniformly in δ.

For each F and label take a most frequent successful coset, using arbitrary defaults on empty leaves. At fixed F and label let pᵢ denote the conditional masses given F of successful copies with that label and coset i, and p their sum. Two successes with this label but different cosets have mass

    p² − Σ pᵢ² ≥ p(p−max pᵢ) ≥ (p−max pᵢ)².

Sum over labels, average over F and use Cauchy. The overall loss of successful samples where the chosen coset is wrong is at most the square root of N times the preceding two-copy bound, below 2^−300.

## Removing the extra columns

Take a fixed column dependence of W supported exactly on K, written as coefficients aⱼ for j in K. The scalar T=Σ aⱼ Yⱼ is determined by a target coset on any six-column extension H of K. Choose two such extensions with raw opposite group sets F₁,F₂ and labels L₁,L₂ as above. They can coincide. Except for two losses of 2^−300, both predictors give T on E.

Keep the common groups F₁∩F₂ and both labels. The two predictions are independent given these data on the original unconditioned marginal. Indeed the groups are independent raw words of a single uniform packet. Each label consists of separate observations within the individual groups, so conditioning on their tuple preserves independence of the remaining groups. The extra groups used by the two predictors are disjoint.

Keep a list of predictions having conditional mass at least 2^−200 under the first predictor. Its size is at most 2^200. The two predictors agree on an omitted value with conditional probability at most 2^−200 by independence. This is charged before conditioning on E. If the raw sets coincide, the predictor given the common data has a single value with no further loss. Thus the scalar T is predicted up to this list using only the common raw groups and the union of the labelled chunks. When using the list to bound the event, guess all those labelled chunks at three bits per digit and union over guesses. This last union applies to the list test alone. The preceding losses were already on the original marginal.

## The two supports

On columns 1 through 6 of the overlap, take two independent vectors in the kernel of W. They exist because W has dimension at most four. Use the partition into projective directions of [sixcolumns](sixcolumns.md). All choices here are fixed before setup. This time singleton supports are allowed, giving 813 labelled partitions. For any resulting support K and t in K, the prediction list for T and the remaining target slots in K give a list for slot t using aₜ≠0. The sign projection is injective on these short slots.

As in sixcolumns, take one test per side. A test predicting group r on side i uses indices (1−2i)(g−r) modulo eight for group g. On the target side charge three bits per required chunk of the other target slots in K. Use arrays v,w for those costs. On the opposite side keep the common raw groups of the two extensions and charge the labelled chunks and list as a single cost e or f in bits. Require that the reflected opposite-side common group sets in the two tests are disjoint. Guess at index zero on each target side and resolve all other target overlaps by the cheaper weighted guess as in dualpair. With p,h the predicted prices, the better bound saves at least

    [c (ph − h v₀ − p w₀ − Σ_{j=1}^7 min(h vⱼ,p wⱼ)) − h e − p f] / (p+h)

bits before the density factor η^c<2. The two-rank identity applies since the only raw groups exposed are the common opposite groups and the target groups left unguessed. In particular the extra groups used by the coset predictors are absent from this comparison.

The checker [thirdrow.py](thirdrow.py) takes the best two tests for each partition. The minima are 8304/19 bits for d=1 and 2072/5 bits for d=2. For fixed W and fixed multiplier the better test is known by the raw ranks before setup. Thus only one test's errors are charged. No union over partitions is needed.

## Integration and constants

With combined whole-packet rank h₀≥2 for the larger row, the full observed span has dimension at most 2h₀+5 per sign, including the three extra observations. Thus the membership price 8^((2h₀+5)D) q^(−1024h₀) is below 2^−10239, with the worst case at h₀=2. The other row on its own marginal has the same bound using its own rank sum. Integrate the two products as in dualpair, retaining the extra equations throughout. Run the checker with assertions enabled after its prerequisites. It allows 946 pairs and both signs in the common exclusion.
