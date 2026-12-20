# A rank bound for a monomial relation between two product rows

Fix any of blocks 23 through 28 at the original honest proposal law. Let i and j be two distinct rows in the window, including endpoints if desired. On a big sign s suppose
$$
                 B_{j,s}-\lambda B_{i,s}\in M_s,
                 \qquad \lambda=cX^k\ne0,
$$
for a scalar monomial acting on that component. The space $M_s$ has dimension a, is supported on the 256 low columns and is known before reading any T0 values. In particular for a local duplicate use
$$
                M_s=L_{ij,s}\cap X^*
$$
where the local span uses only the T0 labels meeting the two rows and $X^*$ denotes low support. For a whole relation on both signs take the smaller such dimension. No remaining rank or placement of K is assumed.

Let $r_{ij}$ be the rank of all those T0 labels on **either** T0 sign. Set $d=\min(3(i-j)\bmod11,3(j-i)\bmod11)$, between one and five. Let b count the end pieces of width below d in the common refinement of the two rows' eleven-slot cuts. Then, outside the comparison exception,
$$
          r_{ij}\le \max(1,2\lfloor a/d\rfloor)+b,
          \qquad 0\le b\le2.                                      \tag{1}
$$
The two signs of the T0 rank and the sign of the relation are independent choices. For high K one may use either $L_s\cap X^*$ or the local space just given.

## The path

Mark the columns at every label boundary on either row, including the two ends of the row. Extend the eleven-slot grid to the left of the source start 16768 if needed. Such an artificial label represents known fixed data and has zero observation vector. Likewise any zero input label is a zero vector. The interior boundary positions on the two rows differ modulo eleven by $3(i-j)$ up to sign. Their boundaries alternate since the widths are eleven. Each piece of the refinement joins its covering i label and j label by an edge. The vertices in this order form a path, with a new vertex at each boundary. Each vertex carries the input vector of its T0 label on the rank sign. Two occurrences of one physical label in different rows are separate vertices with the same vector.

The interior edge widths are d and $11-d$. Drop an end edge if shorter than d, deleting its end vertex. This costs at most one dimension of the span per deleted edge. Use the remaining path throughout the next two tests.

## Two applications of conditional projection

Choose a maximal family of t edges whose list of $2t$ endpoint vectors is independent. This can be done greedily in path order, testing vectors with multiplicity. The union C of their column sets must satisfy $|C|\le a$. Indeed if $|C|>a$, take a fixed nonzero equation annihilating $M_s$ projected onto C. Apply it to the difference in the hypothesis at fixed $\lambda$. Its variables are the slots of the chosen independent T0 labels. At any column with nonzero coefficient both corresponding slot coefficients are nonzero, and no physical slot is repeated. A label crossing a row boundary supplies different slots to the two rows. After holding all but one involved label and the opposite T0 components, `deficient/one_sign.md` gives a hit probability below $2^{-137}$. Thus $td\le a$ outside this event. More precisely the projection of $M_s$ onto C must be onto, by exactly the same equation test for any deficient projection, even when $|C|\le a$.

Let H be the span of the $2t$ selected vectors on the rank sign. Hold these whole labels **and every opposite T0 component**. All vertices with vector in H are now known on both signs, even if the span on the opposite sign has a different rank. On the chosen sign the remaining labels still have the uniform affine law given by the quotient by H.

Every edge has dependent endpoint vectors in the quotient. Otherwise its two endpoints could be added to the chosen family. Thus each consecutive run of nonzero quotient vectors spans one direction. If there is no known vertex the quotient rank is at most one. Otherwise each such run has a boundary edge to a known vertex. Choose runs with directions forming a basis of the quotient span and take one such edge from each, deterministically. On these columns only the chosen nonzero endpoints can be unknown. Their labels are independent after the exposure since their directions are independent modulo H. The earlier difference values on C are now known. Restrict $M_s$ to their affine fiber. If the fiber is empty the relation fails. Otherwise its direction has dimension $a-|C|$ by the first projection test. The chosen boundary edges are disjoint from C, since each has an unknown endpoint. Write e for the quotient rank. Their union contains at least $ed$ columns, on which the known endpoint values contribute a translation. The second conditional projection test into that affine fiber gives
$$
                   ed\le a-|C|,\qquad (t+e)d\le a .
$$
This argument compares against the candidate affine space known at the second observation. No conditional law given a successful first test is used. The trimmed rank is $2t+e\le2\lfloor a/d\rfloor$. With no known vertex the rank was at most one since then $t=0$. Restoring the b omitted vertices proves (1).

The proof works also with any integer cutoff from one to d in place of d, dropping only end pieces shorter than that cutoff. Both tests use the input matrices alone to choose the edges. There is no conditioning on whether the monomial relation holds.

## Cost

For both the local and global choices of space allow six blocks, ten bands, 512 masks, $9\cdot8$ oriented pairs, four sign pairs, two spaces, five cutoffs, two stages and $2048q$ monomials with $q=2^{32}-99$. At $2^{-137}$ per equation this costs less than $2^{-66}$ after the $251/250$ selection factor. In fact neither space nor the choices of edges depend on the band or mask when both are taken directly from the T0 input. The displayed allowance keeps them anyway.

## High bands with two surviving signs are excluded

Continue `twosigns.md` through the common moving set D, with $m=|D|\ge3$. For high bands in blocks 24 through 28 that argument gives $f=g=1$, each pair in D satisfies the local monomial relation and each interior outside D has at most one variable slot. The second numerical scan in that note and the top-plane test are unnecessary for this conclusion.

The exterior rank on a surviving sign is at most $p-7$, so the space $M_s=L_s\cap X^*$ has dimension $a\le p-8$. In particular $p\ge8$. Put any moving interior first in a T0 basis on the sign of rank p. At most 25 labels can meet it. After its labels are read, all other rows have cap $p-7$ and at most seventeen slots can be missing at the outer cuts. Thus
$$
                    11(p-25)\le8(p-7)+17,\qquad p\le78.
$$
Choose a pair in D maximizing d. At $m=3,4,5,6,7$ respectively its distance is at least $3,4,5,5,5$, by the seven physical residues. Reading both rows first costs $r_{ij}$ labels. The remaining $m-2$ moving interiors and the two endpoints have cap $p-7$ after one such anchor, and the other $7-m$ interiors have cap one. Hence
$$
           11(p-r_{ij})\le m(p-7)+(7-m)+17 .
$$
For every $8\le p\le78$ and every m in the table, this lower bound on $r_{ij}$ exceeds $\max(1,2\lfloor(p-8)/d\rfloor)+2$ by at least two. This contradicts (1). Block 23 was already excluded by the first scan in `twosigns.md`. Thus a high-band miss with both post-target ranks one and at least three moving interiors on each sign is excluded.

Run `python3 -B paths.py`. It computes the distances and rank contradictions directly. The vector check separately exhausts all paths of six vertices over the three-dimensional binary space, including repeated labels, zero vertices and nontrivial contractions. It checks the two edge selections and the rank implication. The projection argument and its application to the honest setup are written proofs.

### One sign suffices

More generally a high-band miss cannot have **even one** sign of rank one after K moving at least three interiors. Use the single-sign exterior estimate of `twosigns.md` on that sign. It gives $\max(f,g)=1$ since the exterior dimension is at most $p-7\max(f,g)-3U$. After K the endpoint-only comparison of `residualrank/split.md` ensures that interiors span each surviving sign. Thus the other sign has rank zero or one there. Rank zero gives the frozen-sign high-band exclusion of `rankone.md`. At rank one there is a varying interior on the other sign. A row active on just one sign together with a row active on the other sign would give the forbidden joint projection onto two interiors, as in `twosigns.md`. Consequently the two moving sets coincide and the preceding count applies.
