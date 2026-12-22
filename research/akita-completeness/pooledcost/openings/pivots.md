# Two sets of pivots with limits per group

Suppose the words in a list are uniform on a nonempty affine set $Ax=b$ of codimension at most c over a field. The columns are partitioned into bundles. Freezing coordinates outside a subset S of the bundles leaves precisely the constraints with columns in S, with a changed right side. Let $a_i$ be the columns. Define $r(S)$ to be the rank of the columns
$$
 (a_i,t_i a_i)\quad\text{in the bundles of S}
$$
over the field of rational functions in distinct indeterminates $t_i$. We only use these indeterminates to count dimensions. The rank is at most $2c$. Adding at most h new rows of constraints increases every such rank by between zero and $2h$, even if the choice of rows depends on observations made earlier.

## Choosing the bundles

Fix an integer quota k. First maximize $k|S|-r(S)$ over all subsets. A positive value ensures that at least one bundle survives. The maximizing set satisfies
$$
 r(S)-r(S\setminus J)\le k|J|\qquad(J\subseteq S).                  \tag{1}
$$

[BundleChoice.quota and BundleChoice.bands](../pool/modules/BundleChoice.lean) prove the claim about a maximizing set and the retention of bands below, given the bounds on the rank increment.

Here is the version for adaptive extra constraints. Each bundle has a band. With at most h further scalar observations coming later, first maximize
$$
 k|S|-r(S)-(2h+1)\#\{\text{bands in S}\}.
$$
Require a positive value. Freeze the complement of this first set. Once the new constraints are known, maximize the original unpenalized expression **inside** the first set using the new ranks. The second choice cannot lose any band. Losing even one would have cost at least $2h+1$ in the old unpenalized expression, and the new ranks can change the gap by at most $2h$. The retained set is therefore nonempty and satisfies (1) with the new ranks. Use a fixed tie order in all these decisions. There is no restriction on what values the affine observations took.

## Choosing the columns

Write B for the matrix of doubled columns restricted to S, after any new constraints. Let $n_j$ be the number of columns of bundle j. Use the coordinate functionals on $\ker B$. On the union of the bundles of J their rank is
$$
 \sum_{j\in J}n_j-r(S)+r(S\setminus J)
$$
by subtracting the dimension of the vectors supported on the complement. Thus among these coordinate functionals we can choose an independent set with at least $n_j-k$ in each bundle.

To justify the selection, make $\max(0,n_j-k)$ copies of the candidate set of each bundle j. For any subfamily, apply (1) to the bundles represented to see that the union has rank at least the number of copies. Such a family has independent representatives. Induct on its size. If a proper nonempty subfamily meets the rank lower bound with equality, choose representatives in it first and pass to the quotient by their span for the rest. The combined rank hypothesis gives the required bound in the quotient. Otherwise, for more than one set choose a nonzero vector from the first set. Quotienting by it costs at most one dimension in any remaining subfamily, which has at least one dimension to spare. A single set is immediate.

Extend the selected coordinates to a basis on the kernel. The complementary columns are a basis of B, since a kernel vector zero in the basis coordinates vanishes, and the counts agree. They use at most k columns in each bundle. A set of doubled columns is independent exactly when it can be partitioned into two independent sets of original columns. Expand a square minor using the top and bottom rows. Each choice of columns for the bottom minor has a distinct monomial in the $t_i$, with coefficient up to sign the product of the two original minors. This proves both directions, allowing empty minors.

Partition the basis accordingly. Transfer columns from the second set to the first while preserving independence until the first spans all columns of the basis in the original matrix. It also spans all remaining original columns since any additional independent column would contradict maximal doubled rank. The second set spans the original columns outside the first set, by the same maximality. Both are still independent. Thus the first set gives pivot variables for all the equations and the second set spans the variations of the pivot values as the free words change. The two sets together omit at most k words per retained bundle in the [two-pivot estimate](../residues/translation.md#eliminating-the-affine-conditions).

This is a dimension argument about finite affine laws. It makes no independence assumption about the matrix rows or the observations beyond their stated linear parts.
