# Counting simultaneous projection failures from the fixed root

## Local information

Use the [unchanged experiment](../historymass/README.md#experiment), including the corrected six-digit root response. Work before selection with one uniform tape $U$ of 2,560 entries of $R=\mathbb F_q[X]/(X^{2048}+1)$ for $q=2^{32}-99$. The [two factors](../carry/argument.md#local-linear-observations) $K_\sigma$ of $R$ have size $q^{1024}$. Use one fixed, admitted matrix $M$ of 1,024 root rows on the tape, $T_0=MU$, $T_1=S_1 U_{[0,256)}$. No distribution on $M$ or lower bound on the number of active images is imposed.

The [old local test](../lowrankcost/projection.md#local-test) can use a single physical low cell of any character term with at most four participating cells. The low target must be disjoint from the leading cells. For block $b=24,\ldots,28$ and physical cell $r$ the participating $T_1$ row is $8b-124+y$ with $y=\lfloor(r+64)/128\rfloor$. Given a term, write $J\subseteq\{0,\ldots,8\}$ for the distinct row offsets and mark a permitted target $y\in J$. These offsets are the same in all five windows. Put $k=|J|\le4$.

For $z\in J$ and $0\le j<256$ the index $256(8b-124+z)+j-16768$ divided by eleven gives the image and slot of $T_0$ used in row $z$ of this window. Let $I_b$ be all the images used in the $k$ whole rows, $A_b$ those whose eleven slots lie entirely in the target row, $B_b=I_b\setminus A_b$. Thus $T_0[B_b]$ fixes all the other participating rows of $S_1$. Set $a_b=|A_b|$. For each field factor write
$$
 \begin{aligned}
 r_\sigma(I)&=\operatorname{rank}_\sigma M[I,:],&
 r_\sigma^{\rm tail}(I)&=\operatorname{rank}_\sigma M[I,256:2560],\\
 u_{b,\sigma}&=r_\sigma(I_b)-r_\sigma(B_b),&
 t_{b,\sigma}&=r_\sigma(I_b)-r_\sigma^{\rm tail}(I_b),&
 u_b&=u_{b,+}+u_{b,-}.
 \end{aligned}
$$
The first increment measures the new information in the complete images. The second counts constraints supported entirely on the first 256 tape entries.

## An entropy count in one window

For each factor $\sigma$ use the test
$$
 16u_b-3(t_{b,\sigma}+k-1)\ \ge m,\qquad m\ge1. \tag{1}
$$
To count failures, condition on $T_0[B_b]$ alone. The remaining tuple $T_0[A_b]$ is uniform on an affine set of size $q^{1024u_b}$ by linearity and CRT. Even when counting a failure in just one factor, we can use the information in **both** factors.

Fix the chosen factor. Let $W$ be the space of 256-entry vectors whose extension by zero is in the row span of $M[I_b,:]$, enlarged by the other $k-1$ rows of $S_1$ in this window. Restriction to the tail has kernel dimension $t_{b,\sigma}$ in that row span, hence $\dim W\le w=t_{b,\sigma}+k-1$. The space is fixed under the conditioning. If the target row lies outside $W$, some tape variation in this factor preserves $T_0[I_b]$ and all the other participating $T_1$ rows and maps to a nonzero target. Indeed a functional vanishing on that common kernel would be in the span of the constraints. Scaling this variation gives the entire target field.

Each entry of the target $S_1$ row comes from 2,048 balanced base-eight digits. Its projection to **either** factor determines all of them. Equality of two projections gives $a\pm983270775 b=0\bmod q$ for each coefficient difference pair, with $|a|,|b|\le7$. This implies $a^2+b^2=0\bmod q$, so both vanish. Reassembling the eleven slots of every complete image recovers $T_0[A_b]$. This uses the actual [digit order](../law/prefix.hpp#L11).

At most $w$ pivot entries specify a vector in $W$. Therefore the number of possible target rows in $W$ is at most $8^{2048w}$. The probability of losing the direction in this field under (1) is at most
$$
 8^{2048w}/q^{1024u_b}
 \le(2^{32}/q)^{1024u_b}2^{-2048m}<2^{1-2048m}.
$$
The last inequality uses $u_b\le46$. Now release the conditioning. Only **after** counting this event do we use the affine fiber given $T_0[I_b]$ to test the actual word projection. No conditional independence of overlapping windows is used.

Both factors together give the full target row with the other rows held fixed. For $k=4$ every participating physical cell has its own row. One successful factor alone then suffices. Its variation changes both halves of the target by nonzero scalar multiples of the same 1,024-dimensional vector, and the target reads 128 words entirely within one half. There are no co-read words from that row. For smaller $k$ we demand both factors, covering all possible alignments of co-read words.

There are $\sum_{k=1}^4 k\binom9k=837$ marked subsets. A single exception covers all successful numerical tests in both factors and all five windows, applying [earlier first-pass domination](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once through L1. Its reached mass is at most
$$
 1.009\cdot2\cdot5\cdot837\,2^{1-2048m}.
$$
This is below $2^{-2033}$ at $m=1$ and $2^{-28657}$ at $m=14$. There is no union over rotations, frequencies or column pairs. A marked set that meets the test has an exact projection outside that common exception.

## Why all five failures require at least 153 missing dimensions

Let $I=\bigcup_b I_b$ and
$$
 \Delta_J=\sum_{\sigma}(|I|-r_\sigma(I)),\quad
 d_b=2a_b-u_b,\quad d=\sum_b d_b,\quad
 a=\sum_b a_b,\quad o=\sum_b|I_b|-|I|.
$$
Then $d\le\Delta_J$. To prove it process the windows in increasing order, except in decreasing order when $y=0$. Complete images from the target are disjoint from all images in earlier windows in this order. Only offsets 0 and 8 can represent the same physical row across neighboring windows. A complete image never straddles a row boundary. Add $B_b$ before $A_b$. Conditioning on the previous span as well as $B_b$ can only decrease the rank increment when adding $A_b$, by the subspace dimension identity. Thus in each factor at least $a_b-u_{b,\sigma}$ new dependencies accumulate in this step. This argument allows arbitrary overlaps among the $B_b$.

If $k\le3$ and all five tests fail at margin one, at least one field in each window has $16u_b\le3(|I_b|+k-1)$. Hence
$$
 \Delta_J\ge 2a-\sum_b\lfloor3(|I_b|+k-1)/16\rfloor .
$$
[Exact enumeration](windows.py) gives minimum lower bounds 202, 177 and 154 for $k=1,2,3$, respectively.

For $k=4$ both factors must fail at each window. Write $t=\sum_{b,\sigma}t_{b,\sigma}$. The sum of all the full ranks is at most $2\sum_b |I_b|-d$. The sum of tail ranks is at least the combined tail rank of the union, which is at least $2|I|-\Delta_J-512$ since deleting 256 columns loses at most 256 dimensions per field. Consequently
$$
 t+d\le512+2o+\Delta_J,\qquad
 32(2a-d)\le3(t+30).
$$
Eliminating $t$ and using $d\le\Delta_J$ gives
$$
 32\Delta_J\ge64a-3(542+2o)\ge64\cdot111-3(542+194)=4896.
$$
Here $a\ge111$ and $o\le97$ follow from the [integer windows](windows.log). Thus $\Delta_J\ge153$. [allFive](BlockCover.lean) checks the implication from the five simultaneous inequalities. The [independent layout control](controls.py) starts at all 11,264 native slots and checks the exposure order. It also checks overlapping rank inequalities on every binary matrix with five rows and three columns.

For every fixed root, all terms whose $J$ has $\Delta_J\le152$ therefore have a full projected block except on the common event of mass below $2^{-2033}$. A sufficient global condition is combined rank at least $2048-152=1896$. The local version only uses the rows read by the term, at most 484 root images. The margin test (1) can also hold when both bounds on the deficit fail.

## A rank-three family

Use just the first four windows. Label the offsets by $y=3a+b$ over $\mathbb F_3$ and associate the four symbols
$$
 (b,\ a+b,\ 2a+b,\ a).
$$
Two different offsets agree in exactly one coordinate. If the slopes differ there is one finite agreement, otherwise there is only the last agreement. Add a common constant to each window's symbols, choosing it so that offset 0 takes the same color as offset 8 in the preceding window. Each physical row from 68 through 100 has a consistent color. [isolate](BlockCover.lean) proves that for any target and up to three other offsets some window separates the target from them.

Choose three nonzero admitted prototype rows independent in both field factors. In each physical row choose any nonempty subset of its complete images. Give their root rows the color's prototype or any admitted multiples in that direction that are nonzero in both fields. The multipliers may differ. Set all remaining images read in these four windows to zero, including straddling images. Leave the root outside those windows unrestricted. When the target color is isolated we have $u_b=2$, $t_{b,\sigma}\le3$ and $k\le4$. Hence (1) holds with margin at least 14. The projection statement holds simultaneously with the stronger exception above.

The [native control](native.cpp) places three images per row at the second through fourth complete positions. The prototype rows are the first three coordinate vectors, with all other root rows zero. Thus global rank is three in each field and the tail rank is zero. The three head setup entries are known once the corresponding images are observed. [Reconstruction](native.log) checks 99 images, 4,224 packed cells and eight full nine-row ranks on columns 22 through 32 of the remaining tape. The analytic proof needs just one isolated row in one window per marked set. The sample tests the layout, without making any assertion about the frequency of eligibility.
