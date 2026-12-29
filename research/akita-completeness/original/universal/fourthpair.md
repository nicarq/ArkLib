# A fourth response image even in the two-row exception

Use [fourth](fourth.md), the stock [setup](resample.md), [sampler](../StockSampler.lean), [response and packing](../StockSource.lean), and [fold order](../StockFold.lean). This removes the unpaid f=2 case there for all six of the rows 1,2,4,5,10,11. The conclusion of fourth therefore covers **all eight nonsuffix response rows**, with four distinct bands per row. Use the eight-row exclusion budget in fourth. The result here uses a weighted split of the fourth band where needed. It gives exactly the same halves for energy purposes, without a claim about the literal first and last 64 word positions on that case.

The two halves are a partition of the 128 output words, **each with sixteen weight-one positions and forty-eight weight-two positions**. The partition can be chosen on the multiplier leaf before using the linear setup directions. Use this one partition for all eight digit planes. For either named part, compare nonnegative tests on the 64 words in a fixed order within weight classes. The reference is independent uniforms, or a zero product on the structural-zero branch. No comparison between these two laws is required. The factor is below 12 before the existing first-pass factor. The partition does not require any new protocol randomness. It sums to exactly the original packed square energy for each digit plane, by the paired sum and difference identity, and thus supports the same cutoff, separate Hölder and min-plus steps as [halfbill](halfbill.md). This supplies no joint law between the fourth image and the previous triple, or any spectrum claim on that image.

The proof consists of a rare event which remains measurable after forgetting some native observations, a partition lemma, and a bound of one exceptional multiplier per subset of the output positions. Run fourthpair.py for the stock geometry and arithmetic.

## Native observations and narrow supported spaces

Fix one of the at most three candidate triples of [endtriple](endtriple.md), ignoring selection for now. Take the remaining seven bands, without requiring the earlier bands to be fixed. Let C be the 22 contributing columns of X₁, L its last 21, F the subset with all three output planes present in the row, and e the first column of C. We need just the case that two raw rows contribute active packets on L, neither lowers visible rank when removed, and both total big sign ranks reach seven. Each such raw row sees at most three packets on L. At e there are at most four additional, invisible, packets. Hence each visible sign rank is exactly three and each raw row has three active packets on L. Both full sign ranks are seven. The middle packet in either raw row is wholly on F. These are properties of the input and the geometry.

For this proof observe the **whole** native readings for all touched packets. Let W be their scalar dual row span in the setup. At every band B write W_B for the elements supported on B alone. The big sign components of W are linear spaces of dimension seven over the respective degree-1024 fields. Indeed a whole packet supplies every coefficient functional, equivalently every multiple of its native row by the perfect multiplication pairing, with reversal if using ordinary dot products. Projection to either big sign preserves the support in big slots.

If some candidate B has no supported vector projecting nontrivially onto one big sign, take that B. For a nonzero multiplier either ordinary half is free by the half argument of fourth. Here and below a zero multiplier is harmless. To recall why, a nonzero small output dual supported in a contiguous 64-word half is active on both small signs. Its action on a packed cell is invertible and the same on every cell. A vanishing big projection of the pullback would require paired upper and lower cells in each big slot to differ by a common factor ±ι where ι²=−1, by [quarters](quarters.md). Inverting on full cells, shortness then forces both to vanish.

Otherwise for every one of the seven bands and each big sign the projection of W_B lies on a **single big-field line**. In fact seven nonzero vectors with disjoint support are independent and exhaust that sign's dimension. In particular dim W_B≤2048 over the prime field. Fix one such band B. Also fix Bᵥ from the seven with one big sign free if only the whole visible packets are observed, possible since their sign rank is three. And fix Bₑ with one sign free if only packets at e are observed, possible since at most six packets there are active. These choices precede the setup.

Let X be the 64-big-slot multiplier array in the X₂ row. Write A for the part coming from L and Y for the one or two big slots coming from e. At fixed prospective masks the visible readings determine A. The full readings determine X. All nonraw inputs in C are fixed given the original request and root proposal. This is precisely the nonsuffix geometry of resample. On each of these observation leaves use the original uniform setup conditional on those linear readings. Any admission, previous selection or other history indicators are dropped before integrating a uniform comparison, only after using their required implications.

## A rare event measurable without the invisible packets

Form the input-determined list of all short X on which either ordinary contiguous half at B fails to be onto when keeping the full readings. A failing dual pulls back into W_B. For each of the at most 2q⁶⁴ nonzero output dual choices, its cell action is invertible, so unpacking gives a fixed affine or linear space of dimension at most 2048. Each logical coordinate is a radix-16 digit. Pivoting bounds the list size by

    2 q⁶⁴ 16²⁰⁴⁸ ≤ 2ᴷ,   K=10241.

Project this list to A. The rare event E requires only that the fully represented columns F pass the L1 interval and agree with the F entries of some projected list member. In particular E is determined by visible readings and masks. Every genuine L1 pass with an ordinary half failure implies E.

Fix all prospective L1 masks except the mask of one of the two raw rows. At any visible reading admitting **two distinct values** of this mask in E, subtract the two candidate F responses. Recompose the three digits with coefficients 1,16,256 and undo the fixed packing. The interval [−2184,1911] gives exact recomposition. All other terms cancel, even if their packets depend arbitrarily on the selected one. The difference of the two expanded masks is a unit in the big ring. Indeed it is nonzero with coefficients in [−2,2], and vanishing on either sign would force all its paired coefficients to vanish by shortness. Thus the two list entries and mask values recover the entire raw row on F, in particular its middle packet. That packet's eleven full slots determine its whole native product by radix-eight recomposition.

The middle packet is individually uniform on q²⁰⁴⁸ values before conditioning, by activity and [marginal](marginal.md). The mass of visible readings with two such witnesses is bounded by

    2^(2K+258) q^(−2048) < 2⁻⁴²⁰⁰⁰.

The bound is uniform in the other fixed masks and can be integrated over them. Remove these exceptional leaves for this comparison. On the rest E costs at most **1/M with M=2¹²⁹**, since Stock.masks does not filter h=1 and the colex rank and signs inject into each mask. In particular the same bound applies to E on the visible law after discarding all invisible restrictions. Only this unnormalized probability bound is used.

## An elementary balanced partition lemma

Let 128 linear readings over a field have 32 positions colored red, the others blue. For a set S let r(S) denote its rank. If

    2r(S) ≥ |S|     for every S,

there is a partition into two sets of size 64 with 16 red positions in each, each set of rank at least 63.

First partition into two independent sets by the two-copy matroid union criterion used in [critical](critical.md). Move elements from the larger to the smaller by augmentation until both have size 64. We can treat size-64 independent sets as bases of a linear representation of rank 64. Indeed apply a generic linear map to dimension 64 over a rational function field. Every independent set of size at most 64 remains independent since its independence is witnessed by a minor nonzero at some specialization.

Call the bases I,J with I the one having fewer red elements. If unequal, the total number of red elements in J exceeds that in I. Make a directed bipartite graph with an arrow i→j from I to J when j can be replaced by i in J, and arrows the other way for replacements in I. Each direction has a perfect matching by the determinant expansion of the invertible change-of-basis matrix. Thus there is a directed simple alternating cycle with positive excess of red J vertices over red I vertices, by decomposing the two matchings into cycles. Choose a shortest such cycle.

In each direction the matching on the vertices of this cycle given by the cycle arrows is unique. To see this write the cycle aᵢ→bᵢ→aᵢ₊₁, indexed cyclically. Any different matching from the a side has arrows aᵢ→b_{σ(i)}. For each changed index close its new arrow by following the original cycle from b_{σ(i)} to aᵢ. Each such cycle is proper and shorter. These return paths consist of pairs (bⱼ,aⱼ₊₁) over the cyclic intervals [σ(i),i). The multiset of starts equals that of ends, so the paths cover every pair the same positive number of times. Summing the shorter cycle excesses therefore gives a positive multiple of the original excess, contradicting minimality. Interchanging sides proves the second uniqueness. The reasoning uses vertex colors belonging to I or J throughout.

In either direction any subset of the matching can now be performed simultaneously on the receiving basis. The corresponding square minor has just its matched nonzero determinant term, since an alternative matching there would extend by the unchanged cycle arrows. In particular we may switch the entire cycle and both bases remain independent. If this does not reach or pass 16 red elements in I, do it and iterate. The count in I increases strictly. At the first cycle which reaches or passes 16, switch just a consecutive prefix of the pairs (aᵢ,bᵢ) which attains 16. Such a prefix exists by increments of magnitude at most one. The receiving J stays independent, and in I all but possibly the last incoming bᵢ can be matched to the outgoing aᵢ₊₁ along the prefix. Thus deleting that last incoming element leaves an independent subset of size 63. The cardinalities and colors are exact. This proves the lemma.

## One exceptional completion per subset

Consider fixed visible readings and all masks. Suppose A is nonzero and some completion X=(A,Y) on the list has an ordinary half failure. At a big slot of A containing a nonzero cell, each big sign line of W_B must have nonzero component. Indeed the ordinary half-dual pullback has nonzero projection on **both** signs at this particular slot by the same shortness argument as before. Hence a member of W_B vanishing on that slot vanishes everywhere.

For any short completion X define D_X to be the subspace of the full 128-coordinate output dual whose pullbacks belong to W_B. Equivalently it is the annihilator of the image of the setup directions preserving all touched packets. The following statement uses full duals, which need not individually activate both small signs. If X and X′ are different completions of this same A, then

    D_X ∩ D_X′ = {0}.

In fact the difference of the pullbacks of a common dual belongs to W_B and vanishes on A, so is zero. A cell where the packed multipliers differ has nonzero difference of coefficients in [−30,30]. It is a small-ring unit by the paired-coefficient argument. The common dual therefore vanishes. This reasoning also covers Y consisting of two entire big slots.

For a prescribed set S of output coordinates of size s, the failure 2r_X(S)<s of the partition criterion is equivalent to dim(D_X∩space(S))>s/2. Two such subspaces in the same s-dimensional ambient space intersect nontrivially. Thus **at most one** completion fails for this S. Over all S at most 2¹²⁸ completions fail the criterion. They can be enumerated using only A, the input and masks, without observing the invisible packet values. When no completion has an ordinary half failure the argument is unnecessary.

## Four comparisons and accounting

At a fixed previous triple these branches suffice, in units of a common upper bound on the appropriate independent-uniform test, allowing zero when the multiplier is zero.

1. If the ordinary halves at B are free, use them. Include actual zeros. Cost at most one after dropping all branch restrictions on the full leaves.
2. On an ordinary failure with A=0, replace A by zero, leaving only the contribution at e. Keep only the packets entering e and use Bₑ with ordinary halves, which are free for this substituted multiplier or yield zero. Drop A=0 and the other indicators in the upper bound. Cost at most one.
3. On an ordinary failure with A nonzero where the partition criterion holds, apply the balanced partition lemma to the linear readings on the directions preserving the whole packets, with weight-one positions red. Each chosen half has rank at least 63. On its affine leaf the cost relative to uniform is at most q. Keep E and nonexceptionality and discard the other restrictions. The resulting cost is at most q/M. The choice of the partition depends on the multiplier but no output values on these directions were used.
4. In the remaining case, sum over the at most 2¹²⁸ candidate completions at fixed visible readings and masks. For each, substitute that multiplier and forget the invisible readings. At Bᵥ either ordinary half is free through the visible readings. Retain E and nonexceptionality, which do not require the erased data. This costs at most 2¹²⁸/M.

The sum is at most 2+(q+2¹²⁸)/M<3. This is per previous triple, hence strictly within the earlier factor 12, with first passage accounted for separately as in fourth. Charge the tiny setup loss once per triple and row, well within the stated eight-row exclusion allowance in place of a previous heavy/list charge. No previous triple is conditioned upon. Selection can be made by a deterministic rule from the actual history, using the substitutions only to evaluate upper bounds.
