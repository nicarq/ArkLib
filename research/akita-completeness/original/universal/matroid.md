# Finding the largest set retained by the two-basis test

Use [wordbases](wordbases.md) on the native words T and hold Y, the other C readings. Let R be a matrix whose rows span the annihilator of variations in T at fixed Y. Write r(S) for the column rank on indices S. If words outside X are also held, the new annihilator is exactly the row space of R restricted to X, since the variations are precisely the kernel of that restriction. Keep the geometric calculation on the entire original T.

An eligible word has no digits used by A. In particular every whole word is eligible. A partial word is also eligible when all the unused digits are outside A. Such words may use the full-word sampling law with J empty. On a basis word this gives the required field-cube Parseval bound regardless of the subset used. On any other such word the complete-word estimate applies to the actual projected subset. For a strict subset of ℓ digits the full recomposition kernel maps onto those ℓ positions, since a missing digit has nonzero weight. It is conservative to count just ℓ−1 as before. No ineligible word is used as a basis.

Write E for the eligible indices. Among S⊆E maximize

    D(S)=2(r(E)−r(E ∖ S))−|S|,

breaking ties by smallest size. Put F=E ∖ S and retain X consisting of every index in the span of the columns F, including ineligible indices in their span. Then X passes the two-basis requirement, and every set that can pass using eligible bases is contained in X.

Indeed for each C⊆F, maximality applied to S∪C gives 2(r(F)−r(F ∖ C))≤|C|. By the matroid union theorem for two copies of the column matroid, the maximum size of a union of two independent sets in F equals min_{C⊆F} (|C|+2r(F ∖ C)). It is therefore 2r(F), giving disjoint bases. For maximality let P,Q be any two disjoint eligible bases of a candidate. The dimension gained by adding P∪Q to F is t. Each basis must contribute at least t indices from S. Deleting (P∪Q)∩S from S decreases D by 2t minus the number deleted, which is nonpositive. Minimal size forces the deleted set empty. Thus both bases lie in F, and the candidate is contained in X.

In particular a sufficient lost-rank cost for the 44-row two-basis estimate is

    c = 20r(E) + Σ_{i ineligible outside span(F)} (ℓᵢ−1).

For |S|≤2(r(E)−r(F)) follows by comparison with the empty set. Each omitted eligible word costs at most ten and the two bases use at most 20r(F). One may instead sum the actual ℓᵢ−1 over omitted words and both bases. If all relations are supported only on eligible words then the second term vanishes. For partial support it can be essential. For example a single relation supported on ineligible words forces omission of its entire support in this test, regardless of its rank one. The result removes any separate disjoint-basis search as a hypothesis when the displayed cost fits. It does not make an arbitrary conditional rank deficit alone sufficient.

For completeness, the union formula here follows by a shortest-path argument. Take disjoint independent sets I₁,I₂ with largest total size. Start at the unused indices. For each class i and x outside Iᵢ, declare x terminal if its column is outside the span of Iᵢ. Otherwise draw arrows from x to all members of Iᵢ with nonzero coefficient in its expansion there. No terminal can be reached. Indeed on a shortest path to one, exchange along the arrows in their respective classes and add the terminal to the class it extends. The new sets are disjoint, since each previously occupied path vertex is removed from its old class. Within a class the matrix of inserted columns on removed positions in path order is triangular with nonzero diagonal, since an arrow to a later removed position would shorten the path. Thus these exchanges preserve the two spans, and the final addition increases the total size. This contradicts maximality. For the reachable set A it now follows by closure under arrows that Iᵢ∩A spans A for each i. All unreachable indices are occupied, giving total size 2r(A)+|F ∖ A|. Conversely the formula's upper bound for any C follows by counting inside and outside C.
