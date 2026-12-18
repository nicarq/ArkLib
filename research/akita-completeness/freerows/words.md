# Low response digits from slots that cross a native boundary

## Choosing independent words

Use the [same physical layout](../zerorows/mixing.md#which-response-cells-are-available). For each $0\le r<512$ keep two or three low cells on each side and the other cell in each of their blocks. The two cells of a block share their mask. The retained columns depend only on $\lfloor r/16\rfloor$. The [address check](slots.py) gives 32 layouts, with 180 low columns across them. Let $V_r$ be the set of T0 image indices read by **all** these columns, including the other cells, in rows 65 through 109. Slots outside T0 in these columns use only the fixed root, its L0 response and opening coins. The nonlinear suffix is outside the retained columns. See the [assembler](../moving/history.hpp#L119).

For each layout impose either of the following local conditions on $M[V_r,:]$.

1. All rows outside a fixed set of at most 26 indices are independent modulo the exceptional rows, in both CRT fields. This includes a fully independent projection.
2. The rows form classes of identical rows with independent representatives in both fields and at most 21 copies beyond those representatives in total.

These are marginal conditions. We will never condition on the value of an image outside $V_r$ when using them. The tests need only apply separately for each layout.

Fix a selected low column $j$. It reads 43 distinct indices in the pure late rows. In the first case at least 17 of these are individually free, even after fixing all other images in $V_r$. In the second case discard every class containing a member outside those 43 indices but in $V_r$. At least 22 classes remain. Indeed at most $|V_r|-43$ classes meet the complement, and at least $|V_r|-21$ classes occur in all. See [privateClasses and noOutsideCopy](FreeRows.lean).

For each remaining class choose the occurrence of smallest offset $u$ in the eleven-slot image, breaking ties by row. Keep 17 classes in deterministic order before seeing the masks. One slot reads eight successive layers $8u,\ldots,8u+7$ grouped into native groups of eleven, each group containing 256 words. It uses one or two groups. When a class has several occurrences, indices with the same offset read exactly the same digit variables. Different offsets read disjoint digits but may share a word.

The chosen groups are private to column $j$ among the retained columns. Indeed the preceding retained column has cyclic distance at least eleven, and the following one has distance at least ten. An image touching $j$ can therefore meet another such column only at offsets zero and ten. If this happens for any occurrence of the class, our chosen occurrence has offset zero and reads only group zero. Offset ten reads only group seven. This also covers a wrap into a neighboring row, including rows 65 and 109. The [address enumeration](slots.log) and [sharedImage](FreeRows.lean) check the separation.

Fix the images and words not selected within this marginal, treating a repeated class as one random image. All other cells of the retained blocks are now fixed. The independent varying units are whole native words. Other offsets in the **same** column may read additional digits of a varied word. We retain those contributions.

## The top digit and its carry

Enlarge each uniform centered $q$-word to the grid $[-2^{31},2^{31})$, paying density $2^{32}/q$. The first ten balanced base-eight digits are independent uniform in $[-4,3]$. Their weighted sum $l$ lies in $[-613566756,460175067]$. The top digit has four equally likely values for each $l$,
$$
\{-1,0,1\}\cup\begin{cases}\{2\}&l<0,\\\{-2\}&l\ge0.\end{cases}
$$
The identity is [topFiber](FreeRows.lean). The sign of the fourth choice depends on all the lower digits.

Consider a product of characters modulo 16 on the digits of one word. Combine all coefficients on an identical digit first. Let $k$ count nonzero lower frequencies and $e$ indicate a nonzero top frequency. The absolute mean is at most $(91/100)^{k+e}$.

* For $k>0$, the three common choices contribute at most $3(13/20)^k$ before division by four, using the [eight-value interval estimate](../zerorows/mixing.md#fourier-inversion-for-one-lane). The remaining term has modulus at most one, regardless of the carry. For $1\le k\le10$, $(1+3(13/20)^k)/4\le(91/100)^{k+1}$.
* With only the top frequency active, the mean is a rotation of $(1+z)(1+z^2)/4$ for a nontrivial sixteenth root $z$. Put $y=|1+z|^2$. Then $|1+z^2|^2=(y-2)^2$ and $0\le y\le4-(5/13)^2$ by the earlier sine bound. Thus $y(y-2)^2\le(4\cdot91/100)^2$.
* When all frequencies vanish the modulus is one.

See [commonThree, fourPhases and combineWords](FreeRows.lean). This estimate allows dependence between every digit of a word. Products are taken across independent words.

## Combining coincident masks

One low cell has 16 lanes of eight consecutive outputs at stride 16. The integer convolution before extracting the low digit is bounded by $110\cdot31\cdot4<q/2$. Each lane reads its own word residues modulo 16. A nonzero frequency on the eight outputs, divided by its largest common power of two and reduced modulo two, gives a nonzero binary filter $f$ of degree at most seven.

The transpose convolution for each chosen occurrence now uses **all** L1 masks in its column with the same class and offset. After reduction modulo two this is a cyclic product by the sum of the binary supports, up to shift and reversal. Both preserve Hamming weight, with the reversed filter included among the 255 possibilities. Other offsets in this column have disjoint digits. They can affect the carry estimate but cannot cancel the coefficients of those 128 chosen inputs per class.

For this one column fix the other masks in each sum. There is one fresh mask per selected class because one row supplies just one slot in a column. Write $C_i$ for its support and $A_i$ for the fixed offset. Under the [actual colex law](../refs/stream.rs#L10), the $C_i$ are independent uniform on sets of $2^{98}$ distinct strings. This applies to prospective draws. No assertion of independence between columns is needed.

Concatenate the 17 length-128 products $f(C_i+A_i)$. Each target string has at most $2^{7\cdot17}$ preimages by [the recurrence](../zerorows/ZeroRows.lean) and [affineList](FreeRows.lean). For each block translate the required output by $fA_i$ and specify seven initial bits. Union over all filters and columns gives
$$
\Pr[\text{some concatenation has weight below 397}]
\le180\cdot255\cdot2^{-91\cdot17}\sum_{m=0}^{396}\binom{2176}{m}<2^{-47}.
$$
The [controls](controls.py) include a valid support with distance 31 whose sum with itself has distance zero. The concatenated test can tolerate such cancellations. Merely checking individual supports would miss them.

On success at least 397 distinct digit coefficients are nonzero modulo 16 for each nonzero lane frequency. Multiplication over words and Fourier inversion now give an atom bound relative to uniform of
$$
1+16^8(91/100)^{397}<1+2^{-22}.
$$
The test uses the same 17 slots for all lanes in one column. Its weight is unchanged by the output shift. With at most $6\cdot17\cdot2\cdot256+16\cdot128=54272$ varied words including the 16 T1 cells, the [second norm cost](bounds.log) is at most
$$
\left[\frac{251}{250}\frac{2^{32}}{2^{32}-99\cdot54272}
 (1+2^{-22})^{96}\right]^{1/2}<1.003.
$$

## Order of comparison

First remove unused factors from the nonnegative Fourier envelope and apply [first-passing domination](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) once. Fix T0 for the selected T1 projection. The [middle rank test](rank.md#four-tests-that-use-the-global-deficit) supplies the uniform grid for the sixteen selected products, even with the required unused halves fixed. Integrate these products and bound the dependence on their mate offsets as in the [site comparison](../zerorows/mixing.md#combining-two-single-sides). Drop the rank indicator before taking the marginal on $V_r$. Only now apply the preceding calculation to the low cells and their fixed mates. The conditional law after successful selection need not be uniform.

The resulting factor 1.003 and number of independent sides are unchanged. Hence the [earlier moment bounds](../zerorows/mixing.md#combining-two-single-sides) hold on the good histories. There are ten effective pairs at 96 positions and eleven at the other 416. The [high and mixed estimates](../zerorows/README.md#accounting-for-a-shared-proposal) use zero deductions for vanishing rows throughout this extension.
