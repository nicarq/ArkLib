# The four binary reductions without an extra test on H₀,H₁

Use [beyond.md](beyond.md), dropping its condition 3. Replace the calculation of the four first reductions by this argument. The new charge for the H maps and four reductions together is below **2⁻¹⁷²**, so the stated joint budget there still holds. The argument allows a zero or nonzero root opening. Run [pairedh.py](pairedh.py).

## Two random homogeneous columns per setup cell

On each ordinary setup cell i in [32,64), let hᵢ be the pair of formal multipliers of H₀,H₁. Regard each length-128 polynomial as a homogeneous binary form of degree 127, including leading zeros. A change uᵢ contributes hᵢuᵢ to two degree-254 forms. The joint output dimension is at most 510. In addition we must impose at most one scalar equation from C₁, fixed before the two pairs of binary comparisons.

For the estimate involving **only** the hᵢ, discard irrelevant indicators and use the D₁ step of [free.md](free.md). Specifically, under the weak lift take the interior 86 slots preserving D₀ and at most 65 fixed rows. The opening comparison and D₁ rank estimate there use no hypothesis on the rank of the fixed rows, as neither the choice of the set of released fixed rows nor their independence is needed for this particular rank. The joint cost is below 2⁻¹⁷⁶ including the exterior comparison. Thus the D₁ reduction can be taken uniform independently of the retained root readings for this estimate. On the original marginal either the D₀ multiplier is zero, or it has a nonzero degree-256 digit cell. Such a short cell is a unit on both signs by the paired argument of [grouped.md](grouped.md). Hence the D₀ reduction in the latter case is uniform. This uses its setup marginal before any restriction on later ranks. On the binary grids this gives iid negative-bit coefficients for the two hᵢ components, with density below two altogether. If D₀ vanishes use only the second component as explained below.

On the actual first-reduction test it suffices to have three earlier cells whose h images leave at most 164 dimensions of growth in the formal pair. We prove this assertion before the binary comparison, without conditioning the four new multipliers on any success indicator.

## Three cells

Here is the counting fact used throughout. For a fixed list of n projective roots over the algebraic closure, with repetitions, suppose a random form or list of forms vanishes on a submultiset of size at least k, counting multiplicities. At least binom(k,t) of the labelled t-subsets then specify divisibility by the corresponding degree-t form. If each such divisibility has probability at most 2^(−rt), the event costs at most

    binom(n,t) / binom(k,t) · 2^(−rt).

This follows by taking expectations of the number of successful subsets. For a uniformly binary degree-127 form the bound with r=1 holds for t≤128 because divisibility gives t independent scalar linear equations over the algebraic closure, and pivoting permits at most one binary assignment per choice of nonpivots. For two independent forms use r=2.

First find a nonzero h₁ whose components have common divisor degree at most 81. For a given cell charge 2⁻¹²⁸ if the first component vanishes. Otherwise use its 127 roots and apply the count with k=82,t=38 to the other component. All 32 trials are independent.

Next find h₂ giving nonzero determinant D=det(h₁,h₂) and such that the common divisor g of all four entries has degree at most 32. At fixed h₁ the determinant-zero cost for a given new cell is at most 2⁻¹²⁸ by fixing one of its two components. For a larger common divisor apply the count with n≤81,k=33,t=17,r=2. Charge the 31 failures and union over the possible first index. The two resulting vector columns already contribute 256 dimensions since their determinant is nonzero.

For these two columns put M=(h₁,h₂), N=254−deg g, B=adj(M)/g and V=D/g. For any additional vector h, adding its cell increases the image dimension by at least

    min(128, N − deg gcd(V,(Bh)₁,(Bh)₂)).

Indeed if hu is in the previous image, multiplying by B shows that V divides both entries of (Bh)u. The remaining factor after the common divisor must therefore divide u, imposing the stated number of independent conditions. This argument is homogeneous, so the degree count includes infinity.

For a fixed degree-45 divisor of V over the algebraic closure, divisibility of Bh by it imposes at least 45 independent scalar conditions on h. At each of its distinct roots some entry of B is nonzero, by removal of g. Choose one constant linear combination of the two rows of B whose first or second entry is nonzero at every such root, then a constant column combination having nonzero value simultaneously at all those roots. These choices exist over the infinite algebraic closure by avoiding finitely many proper linear subspaces. Restrict h to this fixed column vector times an arbitrary degree-127 form. The scalar coefficient is coprime to the prescribed divisor, so already this subspace witnesses the rank of 45. Pivot on the original binary coefficients for the probability bound.

Thus a gain below 90 costs at most binom(N,45)·2⁻⁴⁵/binom(N−89,45) per remaining cell. Use N≥222. Take the 30th power and union over the ordered first two indices. The three failure bounds together are below 2⁻¹⁸³ on the binary grid. No conditioning on a selected pair was used. If D₀ is zero, only 255 dimensions are possible and any one nonzero second component already gives 128. Such a cell exists unless all 32 are zero, of probability 2⁻⁴⁰⁹⁶.

## Greedy increments and restricted contractions

Let U denote the two formal maps together with the possible additional scalar equation. Use the three chosen cells first. Add the remaining 29 greedily in decreasing order of **current rank increase** of U, updating after each choice. The increases eᵢ are nonincreasing by submodularity of dimension of sums. They are integers between 0 and 128 with total at most

    510+1−256−90=165.

In the zero case the upper bound is 255+1−128=128. This ordering is fixed before exposing the independent binary grids for B₂,D₂,B₃,D₃, obtained exactly as in beyond.md. Expose their multiplier cells on the first three positions. At step i the attainable changes on that cell, with corrections on the earlier positions only and U held, have codimension eᵢ. Choose a section before observing any new bits.

Let K be the subspace of possible dual relations surviving all previous tests, of dimension d. Initially d≤512. The new equation, restricted to the attainable changes, has the form of the scalar test of beyond.md with four fresh binary multiplier cells and the fixed earlier corrections. Fix all but one of the four new cells x. For two distinct possibilities x,y the difference of their multiplication maps is invertible before restriction since their short difference is a unit. Thus the projection to this row of the intersection of their surviving spaces has dimension at most eᵢ. If both spaces project to dimensions exceeding their respective losses from d by more than eᵢ this is impossible: intersecting either space with the other reduces its projected dimension by at most the other's loss. Apply this to the one with the larger loss. So there is at most one exceptional value per row. Outside probability 4·2⁻¹²⁸ at this step the new dimension is at most

    min(d, floor(4(d+eᵢ)/5)).

Indeed each row projection has dimension at most the step loss plus eᵢ and the four projections together separate vectors. Mark a miss only if the displayed bound fails. Two misses cost at most binom(29,2)·16·2⁻²⁵⁶.

At any time a fixed remaining nonzero candidate can be tested on all unexposed cells in order. At one step fix the three other new binary cells and take a nonzero row of this candidate. With both signs active the list of possible values of its binary multiplier has size at most 2^eᵢ. With one sign active the projected array lies in an affine space of dimension at most eᵢ, by the same restriction argument. Its coordinates in the paired basis have at most four values each and determine both binary digits. The cost is therefore at most 2^(−128+2eᵢ) in either case. Earlier corrections are fixed at each conditional step. Counting at most q^d candidates gives the final charge.

For precision, the finite recursion in pairedh.py uses n remaining cells, budget b, cap c on the next eᵢ and flag f indicating a previous miss. Stop once

    128n−2 min(b,nc)−32d+128f ≥ 180.

Otherwise for each 0≤e≤min(b,c) recurse with n−1,b−e,e and the contracted dimension. When f=0 include also the uncontracted branch with f=1. The checker proves termination by the stopping inequality on every branch from (29,165,128,512,0). The decision to stop uses no future random bits. Charge the no-miss branch at 2⁻¹⁸⁰ and each possible first-miss branch at 4·2⁻¹²⁸ times 2⁻⁵². This last multiplication is legitimate because the final count is conditional on all exposed cells, including the missed one. Adding the two-miss, three-cell and earlier D₁ prices with grid densities gives the claimed estimate.
