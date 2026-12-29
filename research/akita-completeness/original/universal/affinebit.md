# Binary lines through an arbitrary center

Keep the projection to either sign field K of [bitline](bitline.md), with n=2048. Fix any center a∈K³¹, allowing it to be far from the binary grid. Form classes of binary arrays by affine lines through a, excluding a itself. As before a point at the center can use its own singleton class. For the uniform law on the 31 binary slots, **even after a density increase by q⁸⁹(2³²/q)²⁰⁴⁸**, the mass on classes of size greater than 2¹⁶⁷⁰ is below **2⁻²⁷⁰**. Run [affinebit.py](affinebit.py).

## When a ratio acts on many binary words

For w∈K nonzero and slot i, take the domain Dᵢ(w) of binary words x for which

    y = w x + (1−w) aᵢ

is the projection of another binary word. We identify the binary word with its projection. Write n=2048, m=514, s=117. Call w dense when some domain has size >2^(n−s). Then its inverse is dense too, using the corresponding images.

For dense w take any two distinct points in a single domain, and their images. The ratio c of their output and input differences in the rational cyclotomic field of bitline.md is well-defined. All such differences, even from other slots, give the same c. Indeed the crossed products agree on the tested sign and each difference word has entries in {−1,0,1}. Thus the bound on coefficients by 2n in bitline.md applies unchanged. In one of the two orientations, swapping w with its inverse if needed, c is integral in the odd-denominator ring by the same argument with π=X+1. It works for ternary differences because a nonzero ternary difference is nonzero modulo two. Work in that orientation.

For any nonempty Dᵢ(w), choosing one reference input and output gives an affine expression y=c x+βᵢ for **all** its elements over the rational field, with βᵢ integral in the odd-denominator ring. Let M represent c modulo two. If M has full row rank on its first m rows restricted to each half of its columns, the carry argument of bitline.md gives |Dᵢ(w)|≤2^(n−s). Adding βᵢ changes only the affine terms of the upper bit modulo four, since adding its low bit to the low bit of the linear combination contributes a linear carry. The polar cross blocks are unchanged. Density therefore requires an exceptional M. There are at most 2^(1+m+n/2) such matrices.

## How many dense ratios can use one matrix

Fix M and a slot i witnessing density. For w,w′ with this M and w′≠±w, intersect their two domains at i. The two binary outputs on a common input have fixed bitwise difference modulo two, since their linear parts modulo two are identical. If the outputs differ on the set S, their ordinary difference has at most 2^|S| possibilities, and their ordinary sum has at most 2^(n−|S|). Each expression after projection to K determines the input by w′≠±w. The intersection has size at most 2^(n/2).

Choose one representative from each pair up to sign. If there are N representatives, average the sum of their domain indicators over a uniform binary word. The first moment is at least N·2⁻ˢ, the second at most N+N²·2^(−n/2). Hence N≤2^(s+1) by Cauchy. Restoring signs, summing over i and over M, there are fewer than 2^(1670−6) possible dense ratios in the chosen orientations.

## Counting large classes

Orient pairs using the preceding rule if dense and arbitrarily otherwise. For each initial array outside the center a ratio determines its partner. Thus a class of size L>2¹⁶⁷⁰ contains at least L²/4 pairs with nondense ratios. In any such ordered pair u,v choose one slot i with uᵢ≠aᵢ. Knowing uᵢ and vᵢ fixes w. All other initial slots must belong to domains of size at most 2^(n−s) and determine their partners. Consequently the number of such ordered pairs is at most

    31·2^(31n)·2ⁿ·2^(−30s).

Sum over the large classes and divide by the full array count. The checker verifies the bound with the density increase.
