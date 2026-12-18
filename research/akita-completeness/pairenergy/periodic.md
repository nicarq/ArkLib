# Earlier response rows for all periodic inputs

Use the [periodic input hypotheses](../unseen/argument.md#claim-and-scope). Keep the four active anchors and the rank in each field factor. The period $p$ is one of 1, 2, 4 and 8. The query and the admitted matrix $M$ of base-128 digit polynomials are fixed before setup and proposals. For this proof the five column residues may all be active. A nonconstant column pattern means that two of the five columns of $M$ differ.

Use the [same fourteen early and ten late rows](../rotloss/rows.md#layout-and-scope). Work with one prospective L0 proposal, requiring a pass where the digits are read. Under this proposal each mask has 31 sites of magnitude one, ten of magnitude two and 41 independent signs conditional on those positions and magnitudes. Every integer coefficient of the root response is bounded in magnitude by $1024\cdot51\cdot64<q/2$, including on failed proposals. Here $q=2^{32}-99$. The sign arguments below count passing assignments in the unrestricted sign cube.

## Two independent rotations

The first 60 rows of $S_1$ repeat a length-30 string. This string holds six radix-eight slots for each of five responses. The fourteen selected rows advance by $4\cdot256$ slots each. This generates all fifteen rotations by even displacements. The length-256 window contains the full string. In either factor of the [big ring](../retained/argument.md#scope), dependence between successive selected rows makes the string zero or an eigenvector of the two-step rotation. An eigenvalue has fifteenth power one. We claim that on such a dependence each parity subsequence is constant as an **integer polynomial**.

Let $Y=X^{256}$. In either factor $X^{1024}=\alpha$, with $\alpha^2=-1$. The degree of $Y$ over the ground field is four. Indeed $Y^4=\alpha$ and adjoining $X$ to its field has degree at most 256, whereas $X$ has degree 1,024. The subfield of degree four contains the fifteenth roots since $15\mid q^4-1$. In the basis $1,X,\ldots,X^{255}$ over this subfield, each lane of a short slot has representative
$$
 p(Y)=\sum_{i=0}^7 a_iY^i,\qquad -4\le a_i\le3.
$$
The projection distinguishes these short representatives. More generally if a degree-below-eight polynomial of height at most 256 vanishes in the chosen factor, then its paired entries $a,b$ have $a+\alpha b=0$ and hence $q\mid a^2+b^2$. Since $2\cdot256^2<q$, both are zero. See [shortMinor](PairEnergy.lean).

In one lane and parity, write $p_t$ for the fifteen representatives. Either all vanish or none does. In the second case all cyclic relations $p_t p_{t+2}=p_{t+1}^2$ hold in the subfield. Reducing the difference modulo $Y^8+1$ gives coefficients of magnitude at most $2\cdot8\cdot16=256$. Thus every relation lifts to $\mathbb Z[Y]/(Y^8+1)$. Its fraction field is $\mathbb Q(\zeta_{16})$. The ratios $p_{t+1}/p_t$ there are equal and their common fifteenth power is one. An element of order three or five would enlarge the degree from $\varphi(16)$ to $\varphi(48)$ or $\varphi(80)$ by adjoining that root to $\zeta_{16}$. The ratio must be one. This argument also covers a string that is zero in a factor, by shortness.

All five recompositions therefore have the form $(1+64+4096)(a+8b)$. Fix an active entry of $M$. Fix all masks except that row and all but the signs in that mask. Two passing assignments exhibiting a dependence, even in different factors, would give responses divisible coefficientwise by 4,161. Half their difference is still divisible by 4,161 since that number is odd. Its coefficients have magnitude at most $51\cdot64<4161$. Thus the difference vanishes. The integer negacyclic ring is a domain since $X^{2048}+1$ is cyclotomic. The selected multiplier is nonzero, so the two masks coincide. The union over rows and factors costs at most $2^{-41}$ because one fixed active entry tests all of them. The [rank controls](stress.py) include a nonzero two-periodic string and an example of rank two modulo the constant modes.

## Six rotations when columns differ

For the stronger bound let $D$ be the smaller orbit dimension modulo the two-periodic strings in the two factors, as in [the earlier row argument](../rotloss/rows.md#periodic-inputs). We show that $D<6$ on a pass costs at most $1/5864384$ before selection for every nonconstant column pattern.

A cyclic shift of order fifteen diagonalizes in the degree-four subfield. Each nonzero frequency of either parity contributes one dimension to the cyclic span, by interpolation. The quotient discards frequency zero. If $D<6$, in one factor at least three of the eight primitive fifteenth frequencies are missing from both parities. For every lane and parity set
$$
 P(Y,T)=\sum_{i=0}^7\sum_{t=0}^{14} a_{it}Y^i T^t.
$$
It vanishes at those three frequencies over the subfield. Consider multiplication by $P$ in $\mathbb Z[Y,T]/(Y^8+1,\Phi_{15}(T))$, free of rank 64. Modulo $q$ the chosen $Y$ factor and each missing frequency give one zero field component of dimension four. The factors are separable and the missing components are distinct. Rank drops by at least twelve, so the integer determinant is divisible by $q^{12}$ by Smith normal form.

Over the complex numbers that determinant is the product of the 64 primitive evaluations. Summing squared magnitudes over **all** fifteen frequencies and all eight $Y$ roots gives at most $(15\cdot8)^2\cdot16$ by orthogonality. Thus the absolute determinant is at most $3600^{32}<q^{12}$ by the arithmetic-geometric mean inequality. It vanishes. The rational algebra is a field since $16$ and $15$ are coprime and $\varphi(240)=64$. Hence all primitive evaluations vanish in characteristic zero. The [integer and rank checks](periodic.py) and [determinantVanish](PairEnergy.lean) check the numerical separation. Two missing frequencies would give only $q^8$.

The other frequencies have order dividing three or five. Each integer coefficient string is therefore a sum of a three-periodic and a five-periodic string. This decomposition is integral. In the table indexed by $t\bmod3,t\bmod5$ every mixed difference vanishes, so one may use the first column and the differences along the first row. Combine the even and odd strings with weights 1 and 8. For each coefficient the response in column $j$ has the form
$$
 Z_j=C+b_{3j}+64 b_{3j+1}+4096 b_{3j+2}
$$
for integers $C,b_0,\ldots,b_4$ with cyclic indices on $b$.

Take two assignments with $D<6$ and subtract these expressions. If the difference string of $b$ has spread $w>0$, its two extremes both occur in the last position as $j$ varies. Thus the response difference has spread at least $(4096-64-1)w\ge4031$. If $w=0$ that difference is constant in the five columns.

Fix a row whose entries differ in two columns. Freeze the other masks and this row's positions and magnitudes. Give a sign change weight equal to its magnitude. Two assignments at weighted distance at most 14 have response differences of magnitude at most $2\cdot64\cdot14$ in each column. The spread is at most 3,584, so the difference must be constant in the columns. Subtract at the two distinct multipliers. The integer domain property forces equality of the masks. Distinct bad assignments have disjoint radius-seven balls. Each ball contains
$$
 \sum_{i+2j\le7}\binom{31}{i}\binom{10}{j}=5864384
$$
sign strings. Packing in the whole cube proves the claim. This bound covers simultaneous failure in either factor. [The independent count](stress.py) uses a recurrence with the ten double weights.

## Products needed by a moment

Expose $T_0$ and the coins fixing the early response. As in [the original proof](../rotloss/rows.md#layout-and-scope), the first 256 setup entries still range freely. All row independence assertions below apply in both field factors, so the stated products are jointly uniform on their own fibers. Keep the [late orbit dimension of at least six](../unseen/argument.md#step-1-entropy-in-t1) with its earlier exception. Both the early step modulo 30 and the late step modulo $11p$ generate the rotation groups used there.

* For nonconstant columns outside the ball exception, group the early rows in consecutive runs of 6, 6 and 2, and match these with late runs of 4, 4 and 2. A common row combination has periods 30 and $11p$ on the 256 positions. Since $30+11p\le256$, it has period dividing two. Independence modulo those strings kills the early part. The late rows in each group are independent. Apply Hölder with three groups to the [harmonic product](../rotloss/average.md#how-many-factors-use-a-digit). This gives multiplicity three on both sides.
* For any periodic pattern outside the two-row exception, first condition on **all fourteen early products** for this pair. The late span loses at most one dimension modulo the early span. Every common vector is two-periodic, hence fixed by the late step. In a cyclic orbit span the fixed subspace has dimension at most one, since the projection averaging the eleven powers sends every orbit vector to the same vector. In the quotient by this fixed subspace, the first five consecutive rotations are independent by the recurrence argument. Thus late groups of 4, 4 and 2 rows are each uniform even given all the early products. Apply conditional Hölder to these three late groups. Their bounds are independent of the values of the early products. Average the seven early blocks with Hölder exponent seven, using only the two independent rows in each block. This gives early multiplicity seven and late multiplicity three. It requires no independence between early blocks.

For the [single-site estimates](../rotloss/average.md#a-finite-one-site-check), the new rates in millionths are as follows. Each comparison uses the actual balanced grid before taking the root of order twice the read count.

| Multiplicity | Degree two | Degree four | One residual index | Two residual indices |
|---:|---:|---:|---:|---:|
| 3 | 5,636 | 4,227 | 24,910 | 41,600 |
| 7 | 4,942 | 3,082 | 23,920 | 33,830 |

Use the smaller applicable residual rates for all blocks. [The 146 checks](periodic.log) bound the second norms of the three nonnegative harmonic sums by $(148,804000,67)$ for the stronger case and $(250,4500000,143)$ in general. These include the earlier selection factor. The separate probability charge for the ball exception includes $251/250$ once. The smaller two-row exceptional mass fits the earlier $2^{-39}$ reserve.
