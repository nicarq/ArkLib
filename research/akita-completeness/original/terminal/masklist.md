# Using the same arbitrary bits in many prospective mask draws

**Which hypothesis goes away?** In the part U₅≤1,780,000 of [the terminal bound](finish5.md) remove V₃ altogether. In the part U₄≤2,040,000 of [the fifth-stage energy bound](finish4.md) remove B₂ and V₂ altogether. The prices are unchanged. These are bounds under the other indicated tests, jointly with reaching the relevant source. The large-U estimates in those files still use the original tests. In particular neither full probability field follows just from this calculation.

The result holds for every request fixed before setup. In place of any uniformity of the indicated suffix use just its length in bits. In the auxiliary comparison its value can depend arbitrarily on the entire earlier record and setup, including all the T words. It precedes the new stage of independent prospective masks. Only one nonce is selected in the protocol. Several independent draws are used to bound a scalar probability, never to replace a witness.

## One character at a time

Use h=4 or 5, m=128 or 64 and b=32 or 64, respectively. As in [recombination](combine.md), the 2m columns in the first four rows of Xₕ come in pairs. At j<m and row r the first column plus b times the second is P z[mr+j] on passage. Here P is the linear packing permutation with invertible sum and difference blocks, and z is the previous response. Work in the notation p=2³²−99, K of order Q=p⁴. After the linear coordinate changes of [opening](opening.md), any fixed nontrivial prime-field character on the 512 output words before decomposition is the trace character of the multilinear interpolation of a nonzero K-linear form H on the four column cells. In particular it has a nonzero row Hᵣ. No sparsity restriction is imposed. The form is fixed before sampling the setup or masks.

If the polynomial inside this trace is constant, then the K values

    Σᵣ Hᵣ(P z[mr+j]),     0≤j<m,

are all identical. Here and below the K identification is implicit in Hᵣ. For this necessary condition use the prospective linear response and omit passage. On the original selected law, jointly with reach and F₂ at h=4 or F₃,B₃ at h=5, the probability of such constancy is below 2⁻²²⁶ or 2⁻¹⁷⁴, respectively. Subsets of this event have the same bound.

To see the consequence, take the expectation of any one such character over the selected law with its required indicators fixed before the fresh h-th point. On a nonconstant leaf use the derivative estimate (log₂(2m)−1)/Q of [bias](bias.md). Even after adding the constant cases the modulus of this unnormalized expectation is at most 8/Q. The zero character contributes the mass of the event. For a real nonnegative polynomial majorant as in that file, its independent expectation multiplied by this mass is at most the independent expectation. Thus the same Fourier bound applies term by term. No union over characters or projections is needed. At smaller tilts interpolate by Hölder with the mass bound one.

In the small-U parts above, apply this argument after the later positive estimates leave only the U term and the indicated earlier tests. The h=4 mask classes used for the estimate of E₅ concern the *next* proposal, independent of the preceding state. Their choice of tilt can be fixed separately. The h=5 principal term uses the single Hermite estimate in cert5.small. The skipped and fallback terms use the deterministic ceiling. Unneeded endpoint indicators must be dropped by positivity before applying the polynomial comparison. The previous separate J₄ and J₅ exceptions need not be added. Other uses of B₃,V₃, in particular in the estimates of the last four L4 opening rows, are not addressed by the h=4 assertion.

## The random input to the counting argument

Take a union over 4096 proposals at the preceding stage. Fix the record immediately before T₂ or T₃ and retain its full image rank. At h=4 leave all 192·128 bits of the suffix arbitrary, with no comparisons for their construction. At h=5 retain the joint rank of B₃,D₃ on the T₃ fiber. By equal fibers as in [earlier](earlier.md), their four reduced words of length 128 are uniform given T₃ wherever that test holds. We can sum over those outputs under their uniform law and drop the test indicator after taking an upper bound uniform in the remaining arbitrary mechanism. For any such outputs hold their 128 binary cells fixed. Leave the final 64·128 bits arbitrary. The rest of Xₕ₋₁ outside the image cells and this suffix is fixed from earlier data. Extend the conditional law of the arbitrary bits in any manner at impossible records. The T grid charges are η^(128N) with η=2³²/p and N=300 or 96. These are paid once.

Fix all masks except a block of s=4 or 3, in rows 7–10 or 4–6 respectively. At h=4 the active masks are independent uniform on the colex prefix of size 2¹²⁹. At h=5, conditional on a pool with enough accepted candidates, the masks are independent uniform on the accepted shell by [aggregate](aggregate.md). For the s active rows only, dominate this law by the full signed shell at price .7115⁻ˢ by [the inner probability](../uniform/uniform.md). Pool failures do not contribute. All these steps precede the auxiliary repeated draws.

At h=5 if H₂=0 use only 0≤j<52. The 64 arbitrary cells occur at absolute positions [1908,1972), in row 7 at slots 116 through 179. They can only enter row 1 for j≥52 or row 2. Thus the arbitrary bits disappear from all retained equations. The ordered donors from combine.design at these j have independent 32-way choices, with any affected top used only later. In a nonzero row the map of the chosen donor onto K has prime rank four by invertibility of the packing and mask multiplications. After j=0 the cost is at most 32⁻⁽⁴·⁵¹⁾ before the exterior multipliers.

In all remaining cases fix r with Hᵣ≠0, using r=2 for h=5. All s active rows have T cells throughout the response positions mr through mr+m−1. For h=5 their starts are 1152, 1408 and 1664. For a tuple of active masks c let W(c) be the row space over the prime field of the map

    (xᵢ) ↦ Hᵣ(Σᵢ P C(cᵢ) P xᵢ)

from the s unprocessed donor cells to K, where C is negacyclic multiplication. It has dimension four by the same invertibility and is the same space at every j.

## Direct sums from random masks

Independently draw d=15 or 9 tuples of active masks. At a step with the previous spaces in direct sum, their span has dimension at most 4(d−1). The probability that the next space meets this span nontrivially is at most

    δ = ((Q−1)/(p−1)) · 9^(4(d−1)) / Lˢ,

where L is the one-row alphabet size, 2¹²⁹ or binom(128,31)·2³¹.

Indeed choose a nonzero prime functional on K up to prime scaling. Composing with Hᵣ P yields a nonzero prime functional w on one cell. In the ring 𝔽ₚ[X]/(X¹²⁸+1), represent w by the constant coefficient pairing. This pairing is nondegenerate since each coordinate can be moved to the constant position by a signed shift. Undo the fixed final change of input coordinates on the dual. The resulting tuple is multiplication of the mask tuple by the same nonzero representative of w. Project onto a factor X⁶⁴±ι where this representative is nonzero and divide by it. These are fields by the order calculation of combine.md. The projected span still has dimension at most 4(d−1). Each resulting coordinate of a mask is x±ιy with x,y ternary, and the nine values are distinct since two differences of magnitude ≤2 have sum of squares less than p. Thus projection to one factor is injective on mask tuples. Projection onto at most 4(d−1) pivot coordinates is injective on the projected span. This proves the count by summing over the projective choices.

For fixed setup data including the arbitrary bits let a be the chance of the necessary equations in one draw. The probability all d draws meet the equations with spaces in direct sum is at least (a−δ)₊ᵈ by successive conditioning. On averaging the lower bound is at least (E a−δ)₊ᵈ by convexity.

## A single list for all draws

For the opposite bound, fix the d tuples with spaces in direct sum. List the arbitrary bit strings once. A joint success uses a **single** string throughout, so the cost is 2²⁴⁵⁷⁶ or 2⁸¹⁹². For each entry one may ignore whether the mechanism actually returns it. Hold fixed all T cells outside the chosen segments, with the following qualification for h=5.

In the T₃ grid of [images](../images.md) each group consists of six independent radix-32 digits then a four-way lift depending on these digits. If the top of a group crossing the right edge is outside the segment, dominate its conditional distribution by 1/4 on all five possible values, hence an independent top at price 5/4 per word. There are at most three crossing cells or 384 words. A group entering at the left edge has all its earlier low digits fixed and causes no cost. After this comparison expose in increasing j, leaving top choices inside the segment unrevealed until their own step.

At j=0 set the d targets. At each subsequent j use the same 4d pivot coordinates of the stacked map. Conditional on the past and the other coordinates at that step, at most one assignment of those pivots solves the equations. At h=4 all are independent 16-way choices. At h=5 each is a 32-way choice except exactly nine of the 63 steps where it has four choices. The top at such a step depends only on earlier digits of its group. The probabilities are therefore at most 2⁻²⁰³²ᵈ and 2⁻¹¹⁵²ᵈ, respectively.

Comparing the bounds gives

    E a ≤ δ + (2²⁴⁵⁷⁶ · 2^(−2032d))^(1/d)                 at h=4,
    E a ≤ δ + (2⁸¹⁹² · (5/4)³⁸⁴ · 2^(−1152d))^(1/d)     at h=5.

Apply the grid, mask and 4096 selection prices once, outside the root. Run python3 -B masklist.py for the exact counts and inequalities.
