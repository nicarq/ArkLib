# Examples and limitations of the local tests

Use the fixed [inputs and ideal experiment](proof.md#inputs). Each family below meets the two local tests. The displayed constructions have all 57 marks, so the joint L3 bound is 0.8998% for each fixed ordinary query. Rank always refers to each of the two big field factors.

## One to four dimensions

Take a line of [patterns.txt](patterns.txt) for $k=2,3,4$ respectively. There are four length-eight patterns in the alphabet $0,\ldots,k-1$ and 64 pattern indices in $\{0,1,2,3\}$. In each consecutive band of 128 root rows, expand its eight indices to 64 labels and repeat them once, in order. This constructs the 1,024 labels $\lambda_i$. In particular row $128v+s$ matches row $128v+s+64$ for $0\le s<59$. Address $11s+u$ can be repaired at $11s+u+704$ in all eight products.

For ranks two through four assign one root row type per label. Use any admitted independent types with the required tail span, activity and marks, whose columns depend only on $c\bmod5$ except possibly at $c\equiv0\bmod128$. To obtain explicit examples set every entry to 1 and increase the entry in type $\ell$ to 2 when $c\bmod5=\ell$. On the tail the selected $k$ column types give the identity plus the all-ones matrix of determinant $k+1$, nonzero in either field. The five digits are legal since $2\sum_{i=0}^4 128^i<q/2$.

For **rank one** take the first line, with two labels, and use the root row $B$ and its negative. For example take all entries of $B$ equal to 1. More generally allow any five repeating entries with the same exception positions, preserving admissibility of both signs, activity, tail span and marks. Every raw image is $Y$ or $-Y$ for a single uniform big element $Y$. All 1,024 images are determined by any one of them. The two sets of slot symbols are handled by the [signed count](signed.md).

### A space that contains all earlier rows

For these patterns [patterns.py](patterns.py) constructs a space $W_*$ over $F$ and extends scalars to either big field. It contains every early response and all five whole opening rows, for every passing L0 proposal and fixed query.

* Away from the exceptional columns the six response slots repeat every five root columns. Hence any early row is a function of the within-row position modulo 30, allowing for its phase. Exceptional columns occupy only positions 0 through 5 since $6\cdot128=3\cdot256$. Include the 30 residue indicators and the six coordinate vectors.
* Identical root rows have identical [ordinary partial openings](../moving/points.hpp#L87) at the same query. Each contributes 256 words, split into eleven radix-eight planes. A block of eight equal-layout rows therefore occupies exactly eleven big slots. For opening row $r=0,\ldots,4$ and column $j$, put $m=256r+j=11i+u$. The slot is determined by the eight-label pattern at block $i$ and $u$. Indeed its layer $t$ reads the label at position $\lfloor(8u+t)/11\rfloor$ in that pattern, at digit $(8u+t)\bmod11$. Include the indicators of these classes of columns separately for each opening row. This uses no independence among openings.

Take $C=[0,256)$ and assign formal slot $(\ell,u)$ the base-field value $(11\ell+u+1)^2$. This assignment is only used for minor nonvanishing. [Exact elimination](patterns.log) gives the following ranks, unchanged over either extension field.

| Root ranks | Labels | $\dim W_*$ | After adjoining the 43 rows | On the 32 unused columns alone |
|---|---:|---:|---:|---:|
| 1 and 2 | 2 | 203 | 246 | 32 |
| 3 | 3 | 209 | 252 | 32 |
| 4 | 4 | 200 | 243 | 32 |

There is ample dependence among the formal entries. The unused minors may use any 32 of the 43 rows. The [log](patterns.log) identifies the pivot rows. The [physical reconstruction](physical.cpp) independently checks the signed example with the actual balanced digits, setup and pinned masks. Even restricting to every fourth column, the earlier rank 8 becomes 51, with unused rank 32 on the separate final 32-column restriction, in both fields.

### A layout that fails

With constant labels or alternating positive and negative copies, the slot sequence has period dividing 11 or 22. Advancing eleven rows shifts by $11\cdot256$ slots, preserving either sequence. There are at most eleven distinct pure rows, before or after projection. The same argument holds with period four in root rows. The [control](history.log) using four independent row types repeated in order gains eleven dimensions in both fields. This is a failure of the sufficient test. It gives no lower bound on honest rejection.

## Five through 472 dimensions

For $5\le k\le10$ use $(p,d,w,b)=(5,60,52,9)$. For $11\le k\le472$ use $(11,66,108,65)$. Form the 472 disjoint pairs
$$
 (128v+s,128v+s+d),\qquad 0\le v<8,\quad0\le s<59
$$
in lexicographic order. Give the first $k$ pairs different labels $0,\ldots,k-1$. In each remaining pair use the first index modulo $p$ for both. Give unpaired positions their index modulo $p$. Since $p\mid d$ and the first $p$ pairs start at indices 0 through $p-1$, equal labels imply congruence modulo $p$. Every type occurs at least twice. Matching works for all 640 positions, even though the labels need not form a periodic sequence.

Use one root row type per label. Start with all entries 1. For each $\ell<k-1$ increase the entry of type $\ell$ in column $1536+\ell$ to 2. The unchanged common column and the $k-1$ differences give full rank on the tail. Every column is active and both digits are admissible. For the smaller ranks the changed columns have their complete packets inside row 36. The rest of the early rows are shifts of one six-slot sequence with at most three phases since $3\cdot256$ is a multiple of six. Allowing row 36 and the five openings gives $b\le9$. For $k\ge11$ any independent admitted types with tail span, activity and marks work, since all 65 earlier rows are allowed. In each case $\gcd(11p,256)=1$ and $\min(w,11p)-b\ge43$.

[The generator](families.py) checks all 468 partitions. The [pinned checks](history.log) specialize the tagged construction to labels $i\bmod p$ for $p=5,11$, which give the same rank gain even on the last 52 columns. More generally when labels are periodic with period $p\le69$, $s'=59+((s-59)\bmod p)$ gives a match for every $s$. [Fifty periods](limits.log) pass the cyclic criterion on all columns even with $b=65$, provided distinct types are independent and different residues have different labels.

## 461 through 1,024 dimensions

Take $w=108$, $p=11$ and $b=65$. There are [461 image indices](limits.log) in the resulting $43\times108$ rectangle. Independence of those 461 rows suffices for the first test. The separate auxiliary tests access at most 57 rows each. They do not require independence conditional on the other 461 rows.

For $461\le k\le1024$ set
$$
 M_{ij}=B_j X^{i(j\bmod k)}\quad\text{in }R_{2048}.
$$
Choose $B_j$ nonzero with all coefficients in $\{-1,0,1\}$. They can be dense. Negacyclic shifts preserve these entries and the centered bound follows even with all five digits nonzero. Each $B_j$ projects to a unit in both factors by [shortness](../retained/argument.md#scope). The elements $X^i$, $0\le i<1024$, are distinct in either field since $X$ has order 4,096. Every exponent from 0 to $k-1$ occurs among the 1,152 tail columns. After dividing out $B_j$ the tail contains a Vandermonde matrix, so every $k$ rows are independent. The other columns lie in the same image. When $k<1024$, every one of the 1,024 different images is determined by the others. The [checks](families.log) verify the powers and exponent coverage.

For an example that needs CRT repair, take $B_j=1$ on the tail and $B_j=X^{j+1}$ below it. Row zero has only constants on the tail and nonconstant monomials below it. No single base-field linear combination of tail columns can supply such an earlier column at every coefficient. The same local proof applies.
