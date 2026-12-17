# Removing products with other positions in the output rows

The [opposite-sign argument](sign.md) uses seven previously removed directions. This calculation can work when the later root rows are all identical or even zero. It needs a different condition on the earlier rows. It uses no additional setup randomness.

## The root test

Use the [block 15 experiment and layout](../fifteen/argument.md#the-two-raw-readouts). Fix the root and ordinary query independently of setup and coins. Choose an active column $k$ with $6k+5<256$. Let $C=\{6k,\ldots,6k+5\}$. Require that $C$ is disjoint from the [possible supports](../planes/projection.md#experiment-and-notation) of $S_1[1],\ldots,S_1[4]$. Their support elsewhere can be nonempty. A big address is eligible when it avoids every active root column and the possible supports of $S_1[0],\ldots,S_1[4]$.

Number the width-256 pieces of the shared setup starting at zero. For an output row $a$, put $o=512a+224$. The pieces $o$ through $o+63$ multiply the packed digits of $Y=T_1[0]$. The interval $o+64$ through $512(a+1)-1$ uses $T_1[1],T_1[2],T_1[3]$ and the first half of $T_1[4]$. Let $I_i=\{11i,\ldots,11i+10\}$. Require every piece $p$ used below to have eligible big address $\lfloor p/8\rfloor$.

* For $1\le a\le9$ choose three distinct $i$ with $I_i\subseteq[o,o+63]$.
* For $a=0$ use $i=21,\ldots,26$. The first five sets are inside $[224,287]$. Only pieces 286 and 287 of the last set are inside that interval. The remaining nine multiply digits of $T_1[1]$.

For each chosen $i$, find helper indices $j$ with $j\equiv i\bmod8$ and $I_j\subseteq[o+64,512(a+1)-1]$. Let $M_s$ denote the matrix of eight root rows with indices $128b+s$ for $0\le b<8$. Require fixed scalars $u_j\in F$ with
$$
               M_{\lfloor i/8\rfloor}=\sum_j u_j M_{\lfloor j/8\rfloor}.
$$
The equality holds for all columns and coefficients, using the same weights for all eight rows. The same helper can be used multiple times. The [scalar search](layout.py) flattens each matrix and solves this linear system. Its default uses only helpers in the target row. The ordered extension below also uses other rows. A second routine checks each entry and every piece directly. The proof allows polynomial entries satisfying the matrix equality.

## Conditional law

Fix a passing L0 proposal. The six positions of $C$ contain a nonzero response digit except for the [joint anchor event](../fifteen/argument.md#root-conditions-that-suffice) of mass at most $2^{-128}$. A nonzero short digit is a unit in the large ring. The tape address for that digit does not occur in the other four rows. Therefore $Y$ is uniform even after conditioning on $T_1[1],\ldots,T_1[4]$ alone. This follows by varying the selected tape entry while keeping all other entries fixed.

Full surjectivity is still tested on the fiber of [all earlier observations](../fifteen/argument.md#exposing-just-the-data-needed-by-this-block). We use a necessary condition for its failure before making those additional observations. Conditioning on the full root images at the probability step could determine $Y$.

## Weighted equations

Suppose an output functional is nonzero on row $a$ and its pullback is a combination of earlier observation functionals. Project to a chosen $I_i$ and sum the eleven covector equations with weights $8^\ell$. Do this also for its helpers. Subtract the helper sums with weights $u_j$. These are linear operations on the equality of functionals. The argument never changes the setup used by the protocol.

* Each of the eight B0 terms recombines to a raw chunk of the corresponding root image. The common residue modulo eight selects the same 256 coefficients in every image. Multiplying the matrix identity by the common tape cancels those terms exactly. See [translated](Strips.lean). The D0 term becomes an ordinary product with a fixed combination of raw openings. Its list dimension is at most 511.
* Only output $a$ contributes on any of the selected pieces. Its functional is the same on the target and helper pieces. After fixing that functional and conditioning on the other four early images, all helper output terms and the nine extra terms in chunk 26 are fixed translations. No extra output functional has to be counted.
* The root, ordinary root-response and early whole-product terms vanish by eligibility. In row zero the first binary product can still act on pieces 231 through 255. As in [the earlier boundary calculation](../defect/head.md#three-ways-to-test-an-output-row), enumerate all $2^{6400}$ bit patterns and allow an additional 255 parameters. Every helper piece has index at least 288.

The list problem has the same dimensions as in [the previous estimate](../defect/head.md#a-dimension-bound-for-joint-ordinary-products). For one active small CRT factor, intersecting a translated list with the paired subspace gives either an empty set or a translate of the intersection of its direction space with that paired subspace. The bound is therefore 255 dimensions on regular rows or 383 at the boundary. For two factors the bounds are 511 and 766.

The random digit coordinates in the selected chunks of $Y$ are disjoint on the comparison grid. Conditioning on the other four images changes none of their probabilities. The helper terms can overlap one another because they are fixed in this calculation. The [three complete chunks and the first-strip count](../defect/head.md#atom-bounds-for-the-recombined-small-polynomials) now apply unchanged, including the two low-weight pieces of chunk 26. The sum over rows is less than $2^{-720}$. Add the anchor event and use [first-passing transfer](../defect/head.md#probability-transfer) to obtain the joint energy tail below $2^{-89}$.

## Borrowing positions from other rows

Fix a permutation of the ten output rows before sampling. For a failed surjectivity test, take the first row $a$ in this order with nonzero output functional. All earlier output functionals vanish in this particular bad pullback. We do not condition the setup distribution on this event. Instead we bound a necessary event for each possible first row and take a union bound.

Now each helper $j$ may be in another row $b$. Keep all eligibility, congruence and matrix requirements. The helper interval becomes $I_j\subseteq[512b+288,512(b+1)-1]$. Thus the helper still sees only the four known images. A row earlier than $a$ gives no additional output term. A helper in $a$ uses the same fixed output functional as the target. For distinct helper rows later than $a$ in the order, enumerate every possible output functional, including zero. One such row costs a factor $q^{128}$ across **all** the chosen chunks, even if the proof uses it more than once.

Let $n$ count the distinct later helper rows in the union of the selected combinations for $a$. Given each tuple of later functionals the known terms still produce a translation of the list. These known terms can act on both small factors even when the target only acts on one. Intersect the translated list with the target factor as in the previous argument. The direction of the intersection lies in the paired space regardless of the translation. [firstActive and translatedLists](Strips.lean#L269) verify the choice of row and the finite union.

For $a>0$ require $n\le2$ and at least $3+n$ complete target chunks. For $a=0$ require $n=0$ and the same six targets as before. Write $A=5\cdot2^{-33}$ for the [maximum atom on the comparison grid](../defect/head.md#atom-bounds-for-the-recombined-small-polynomials). For $a>0$ the resulting per-row cost is bounded by
$
  q^{128n}\left(\frac{2^{32}}q\right)^{2048}
    \left(q^{639} A^{256(3+n)} + 2q^{319} A^{128(3+n)}\right).
$

| Later helper rows | Complete chunks required | Per-row probability |
|---:|---:|---:|
| 0 | 3 | $<2^{-1571}$ |
| 1 | 4 | $<2^{-1400}$ |
| 2 | 5 | $<2^{-1230}$ |

[Exact arithmetic](bounds.py) shows that one fewer complete chunk gives a bound above one for each of the last two cases. Even with the larger costs the row sum stays below $2^{-720}$. This is a counting argument over possible bad functionals, with no assumption that the actual output rows or their coefficients are independent.

## Example with five active rows

In the [constructed input](layout.py), the first 58 matrices $M_s$ vary affinely in $s$. Any two distinct usable helper indices with distinct band numbers in this range suffice for interpolation. The active columns are 38, 61, 86, 128, 171 and 228 through 233. Columns 61, 86, 128 and 171 activate the other four rows while avoiding the anchor positions. The rows in bands 59 through 127 all have a single one in column 38.

In the [archived replay](history.log), all five early images were nonzero. The [C++ check](history.cpp) verified the packed outputs including the known translations, the opening combinations and all 264 B0 cancellations. The same test applies to the old constant-tail example. Altering one earlier coefficient as a quadratic function of the band modulo 31 defeats the interpolation search on the opposite-sign fixture. The sign argument still applies there.

## A seven-dimensional example

The third replay modifies the early matrices to have seven independent flattened directions, using powers two through six modulo 31 in five different entries. The five early images stay nonzero. Every band from 58 onward has identical rows. The earlier checker and every same-row interpolation test leave all ten rows open.

The [verified order](layout.log) is $1,2,\ldots,9,0$. Row 1 uses rows 4 and 5 as later helpers. Row 2 uses 3 and 4. Row 3 uses 4. The remaining rows use no later helper. Moving row zero to the front invalidates the certificate. [The replay](history.log) checks 304 raw cancellations on 38 targets. In addition to the matrix identities, it tests the known translations under distinct small-ring multipliers for the contributing output rows, setting the earlier multipliers to zero. The proof counts all possible values of those multipliers.

## Treating the first five rows as a group

There is a stronger rule for a fixed group $G$ of five rows chosen from $1,\ldots,9$. For every $a\in G$ require five complete eligible target chunks. Their helpers must all come from $G$ and meet the same offset, matrix and support tests. The other rows use the ordered test with $G$ already accounted for.

Consider a failed output test. If any row in $G$ has a nonzero functional, choose a row in $G$ with both small CRT components active if one exists. Otherwise choose any active member of $G$. This leaves two cases.

* **Both components.** Each of the four other functionals has at most $q^{128}$ choices. Use the two-component bound on the target row.
* **One component.** Every member of $G$ has at most one active component. Each of the four other functionals now has at most $2q^{64}$ choices, including zero. The component may differ between rows. Since we enumerate the entire translation, the paired-dimension argument still only needs the component of the target.

For a fixed target in $G$ the sum of the two charges is
$$
   \left(\frac{2^{32}}q\right)^{2048}
     \left(q^{639+4\cdot128}A^{1280}
       +2q^{319}(2q^{64})^4 A^{640}\right)<2^{-1220}.
$$
This enumeration needs no independence between output functionals. If all five functionals vanish then the remaining rows can use the five as helpers at no cost. This is a case split on one hypothetical bad pullback. Taking the union over all possible target rows still gives less than $2^{-720}$ before the anchor charge. [The check](bounds.py) also detects that using just four target chunks or paying for a fifth other functional would make this estimate vacuous.

The [grouped tests](layout.log) use $G=\{1,2,3,4,6\}$. Row 5 has only four complete target chunks. The first 58 flattened matrices in the three inputs span eight, nine and ten dimensions respectively. Every later row is the same. The individual ordered search found no first row on these inputs. Grouping the five rows recovers all ten outputs in each case, with 25 targets in $G$, three each in rows 5 and 7 through 9, and six at the boundary. For the ten-dimensional example the [C++ replay](history.log) checks 344 raw cancellations on 43 targets with all five early images nonzero. Removing one target from a member of $G$ fails the independent schedule check.

## Searching the first group

For these inputs only rows 1, 2, 3, 4, 6, 7, 8 and 9 have five complete usable chunks. The [independent group search](groups.py) tries all $\binom85=56$ groups. It checks span containment by rank separately for each of the eight offsets. For each successful group, the search generates and validates a full list of coefficients. The remaining regular rows use three groups of pieces each. The boundary uses its usual six.

| Early matrix span | Groups that can start | Groups with all ten rows verified |
|---:|---:|---:|
| 8 | 56 | 56 |
| 9 | 56 | 56 |
| 10 | 29 | 29 |
| 11 | 4 | 4 |
| 12 | 0 | 0 |

The [log](groups.log) includes the group $\{1,4,6,7,8\}$ for the eleven-dimensional example. This last extension is a deterministic root computation. The largest grouped C++ reconstruction uses ten directions. For the twelve-dimensional control no group can even start using this rule. It remains possible for another test to cover the same input. The counts depend on the entries as well as their rank.
