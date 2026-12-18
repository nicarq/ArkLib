# Certifying the early rows from the input

## A sufficient condition on panels

Assume the [static input conditions](README.md#which-inputs-are-covered). Split the 2,560 columns of the root digit matrix into twenty panels of 128 columns. Let the first $n$ panels be representatives, with $8\le n\le20$. Require every other panel to copy some representative exactly, and write $b_i$ for the representative of panel $i$. This allows many different orders. A panel supplies $128\cdot6=768$ slots, exactly three early rows. Thus row $x$ has label
$$
 3b_{\lfloor x/3\rfloor}+(x\bmod 3).
$$
Equal labels refer to equal rows for every passing L0 proposal. See [panel](EarlySpan.lean). Require distinct labels for rows 38 through 53, and within each of the [required groups](rank.md#early-tests) of each layout. For the stronger moment bound require all 14 labels in each layout to be distinct.

Write $p=3n$. For each start $s=18,132$ consider the $p$ by $p$ matrix of slots $E[x,s+2y]$ for $0\le x,y<p$. At each step $r<p$ its leading square ends at the low slot of column $c=43r+s/6$. All other entries of that square use earlier columns by [diagonal and earlier](EarlySpan.lean).

For this step choose two distinct root rows $i,i'$ and a signed power $T$ of $X^{32}$. On every column $j$ read by the other entries of that leading square require the integer negacyclic identity $M[i',j]=T M[i,j]$. At $c$ require the sum of the coefficients of $M[i',c]-T M[i,c]$ to be odd. Choices may vary with the step. Columns read only by a larger square or by the other start impose no condition at this step.

### Counting failing pairs

Use the [ideal L0 proposal law](../freeimage/rows.md#early-rows). Fix all masks except $C_i,C_{i'}$. Count their possible integer sums $C_i+T C_{i'}$ on the stride-32 support. There are at most $9^{64}$ since each coefficient lies in $[-4,4]$. For each sum all the other entries of the square are determined on passing proposals. The integer response coefficients have magnitude at most $51\cdot1024\cdot64<q/2$, so reduction modulo $q$ does not change the centered response.

At a first singular leading square in a given CRT field the preceding determinant is nonzero, with value one for the empty square. The projected diagonal has at most one possible value by [oneBadDiagonal](../freeimage/FreeImage.lean). Short-slot projection is injective since the sum of two squared differences is at most $2\cdot7^2<q$ and would have to be divisible by $q$. The full low slot determines the response modulo eight.

An odd coefficient sum makes the difference multiplier a unit modulo two since $X^{2048}+1=(X+1)^{2048}$ there. Lift its inverse modulo eight using $(1+2z)(1-2z+4z^2)=1$ modulo eight. The fixed sum and the low response then determine both masks modulo eight. Coefficients in $[-2,2]$ are determined exactly. See [rotatedPair, liftUnit and shortMask](EarlySpan.lean). This counts at most one passing pair per sum. The counting denominator remains $2^{256}$ for the original two independent draws, with no conditional uniformity assumption.

Sum over both signs, two starts and up to 60 possible first failures. On one proposal the probability of a pass and any failed square is at most
$$
 4p\,9^{64}/2^{256}\le240\,9^{64}/2^{256}<2^{-45}.
$$
On success the second square lies in both $J_0,J_1$ and in $[32,256)$. The first lies in both $J_2,J_3$. The early matrix has rank exactly $p$ in each sign on every correction region. Every $d_a^\pm$ is zero. Hence scalar repair gives the half bound at $p\le42$ and the window bound at every $p$. With general CRT repair the window bound holds at $p\le42$. Use the [local deficit table](rank.md#early-tests) when it improves these choices.

## Dense inputs of ranks 1003 through 1024

The [generator](family.py) takes $n$ and an integer $1003\le k\le1024$. The usual order is $b_i=i\bmod n$. Six additional orders change only later copies. They are listed in `REORDER`. For example at $n=15$ use panels 4 through 8 in the last five places. The [enumeration](family.log) checks 19 orders at 22 ranks plus 22 marked cases.

Set $Z=X^{16}$, $Y=Z^2$ and
$$
 V_i=Y^{i\bmod64}\big(1+Y+Y^{3+\lfloor i/64\rfloor}\big)
$$
for the 1,024 row indices $i$. Each has three signed monomials after reduction. The support modulo 64 has a unique directed adjacent pair, identifying $i\bmod64$. The third exponent identifies the quotient. Thus the $V_i$ are distinct. They are units modulo eight by parity and nonzero in both CRT fields by shortness. Each pair $2j,2j+1$ satisfies $V_{2j+1}=YV_{2j}$.

Use $k$ scalar coordinate vectors $\lambda_i$ for the first $k$ rows, one basis vector per row. For remaining rows use the [specified signed sums](family.py) of those vectors. Each has coefficient sum one and entries of magnitude at most two. Tag a representative column by an index $j<k$ or leave it untagged. With a tag set
$$
 M[i,c]=V_i(1+Z\lambda_{i,j}).
$$
Without a tag use $V_i$. Copy whole panels as prescribed. The even powers of $Z$ alone distinguish the rows in each column. Every entry is nonzero and every coefficient has magnitude at most two. Five digit planes are admissible since $2\sum_{a=0}^4 128^a<q/2$. Each tagged column affects at most one basis row and up to 21 extra rows. An L0 response coefficient has magnitude at most $3\cdot2\cdot1024+3\cdot2(1+2\cdot21)=6402$, inside the six-digit range.

### Assigning the tags

Let $L$ consist of the representative column indices that occur in the tail, panels 11 through 19. Sort the $2p$ diagonal columns of the two squares. Assign column number $j$ in this sorted list the tag $2j$. Reserve all these columns first. Process the list backwards. For the current column choose the least unused member of $L$ outside its own leading square for tag $2j+1$. If the diagonal column is absent from $L$ also put tag $2j$ at a second free such position. Finally place every unused basis index in a different free member of $L$.

The placement check verifies existence at every step, every tail tag and the actual set of earlier reads. Pair rows $2j,2j+1$ for the current diagonal. On all earlier reads in this square their multipliers agree after the shift $Y$. On the diagonal the difference is $-YZV_{2j}$, with odd coefficient sum. This proof permits the second tag to appear in later squares. Reserving both entire squares throughout would run out of columns for the larger examples.

### Rank and repair

In each CRT field select one tail column for each tag. On the first $k$ rows the resulting square, after division by the row factors $V_i$, is $ZI+\mathbf1\mathbf1^\top$. It is invertible since $Z\ne0$ and $Z+k\ne0$. The latter follows because $X$ has degree 1,024 and $X^{16}+k$ is a nonzero polynomial of degree 16. See [rootKernel and scaledColumns](EarlySpan.lean). For every extra row $i$ the coefficients $V_i\lambda_{i,j}/V_j$ express it as a linear combination of the first $k$ rows, by [dependentEntry](EarlySpan.lean). The ranks are exactly $k$ even on the tail. All tag types occur on the tail. If an untagged column occurs, an untagged copy also occurs there. This gives scalar repair.

In the marked variant take $n=14$ and replace the untagged column 768 by $YV_i$ in every row. This column is outside the tail. The shifted pair identities and the relations among rows persist. All entries in this column are still different. After division by $V_i$, every scalar combination of tail columns has entries in the base-field span of $1,Z$. It cannot give $Y=Z^2$. Thus only the CRT repair argument applies.

At $k=1003$ the first extra row uses all 1,003 basis rows with nonzero coefficients, so every basis image is determined by the others. All extra images are themselves determined. Row 1,012 uses a signed sum on 31 basis rows chosen from [layout zero](../freerows/words.md#choosing-independent-words). That layout sees all 32 terms. No exceptional set of size 26 can contain the support of this relation, and the rows are distinct. Both local alternatives in that earlier argument fail here. All columns also fail its singleton requirement.

## A smaller deficit for every constructed input

The late rows read only image indices in $I=[13,1013)$. Indeed $66\cdot256+16-16768=144$ and $108\cdot256+255-16768=11135$. Dividing by eleven and rounding down gives 13 and 1,012. The [four sets of reads](rankcost.log) have sizes 833, 864, 863 and 863. If any input satisfying the static hypotheses has rank at least 992 on $I$ in both fields, its combined deficit there is at most 16. Restricting to each set can only decrease the deficit by [localDeficit](../partialrank/PartialRank.lean). In particular this argument works for any input with a basis containing the first 1,005 rows.

Every constructed input meets the condition. For $k\ge1005$ the first 1,005 rows already suffice. At $k=1003,1004$ keep basis rows 13 through $k-1$, then append rows $k+1,k+2$. After removing the nonzero row factors $V_i$, the appended rows have coefficient pairs $(1,0)$ and $(1,1)$ on basis indices 0 and 4. No kept basis row uses those indices. The determinant is one, proving independence after appending both rows. This gives at least $k-13+2\ge992$ independent rows inside $I$. The [check](rankcost.py) verifies these entries and counts for every rank. It still applies after marking column 768.

Hence $l_a^+=l_a^-=0$ on all four regions. Since $d_a^+=d_a^-=0$ on the good panel event, the total is 14 field directions. Even the CRT case fits the half comparison. This step uses a small local **deficit** and permits dependencies within the observed set.

## Examples and controls

For rank 1,003 the two bounds below use the global deficit of 42 and the smaller local deficit respectively. Both apply before inspecting any particular tape.

| Panels and order | Early rank | Obstruction to the older 32-row or 14-row test | Global bound | Local bound |
|---|---:|---|---:|---:|
| 8, cyclic | 24 | Only 19 of 32 labels appear | 0.6845% | 0.6845% |
| 9, cyclic | 27 | Only 16 of 32 appear | 0.6149% | 0.6149% |
| 14, marked | 42 | Only 31 of 32 appear, scalar repair fails | 0.6514% | 0.6149% |
| 15, reordered | 45 | Only 23 of 32 appear | 0.6514% | 0.6149% |
| 16, reordered | 48 | Only 29 of 32 appear | 0.7233% | 0.6845% |
| 17, reordered | 51 | Only 29 of 32 appear | 0.6514% | 0.6149% |
| 18 or 19, reordered | 54 or 57 | A label occurs twice in one layout of 14 | 0.7233% | 0.6845% |

The [physical reconstruction](physical.cpp) reads L0 masks from the [pinned assembly](../reference/stage.py). Computations in $Z$ exploit support at multiples of 16. The script checks selected responses by direct summation, compares sampled packed columns with their full 2,048-coefficient expansion and recomputes the two squares in both fields without row swaps. It measures the ranks of rows 11 through 26 and 38 through 53 separately and together. In the nine-panel case the individual ranks are 16 and the combined rank is also 16. The [16 cases](history.log) reuse one fixed mask tape. Their purpose is to catch address, packing and algebra mistakes. The small failure probability comes from the pair count.
