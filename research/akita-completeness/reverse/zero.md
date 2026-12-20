# What if the products have no randomness left?

Use the [notation of the window test](README.md#tests-before-observing-the-target). The dual spaces below use whole big entries. All ranks of a whole-product observation count both large field factors. This argument applies at every fixed request.

## Count the earlier digit patterns

The observation $z$ is uniform on $q^{1024r}$ values independent of the fixed coins. Its digits occupy eleven slots per image. Up to $m\le17$ slots are missing at the two boundaries. Encoding those slots along with $B$ recovers $z$. In units of 2,048 bits, each unknown slot costs three units. There are $r\le422$ dimensions, so $q^{1024r}>2^{32768r-1}$.

Suppose all rows of $B$ must lie in a fixed low-supported space. Select the sign of smaller dimension $a$ in this space. A common set of $a$ pivot entries determines each row over that sign. By [shortness](../carry/argument.md#local-linear-observations), each projected entry recovers the original short entry. For a fixed set of $n$ possibly nonzero rows the pattern costs at most $3(na+m)$ units, including the missing slots. This is an upper bound even with repeated entries. An event requiring
$$
 16r\ge3(na+m)+2
$$
has probability less than $2^{-4095}$. The same argument works with any improved count. We sum over row masks at the end.

## No rank left after z

When $d=0$ the slice bounds imply $t=0$, so $P=L$. Use the low-supported part of $L$, with $2a\le r$. Outside the count exception, $16r\le3(9a+17)+1$ forces $r\le20$ and $a\le10$ by [zeroRankCount](Reverse.lean).

If a nonzero row of $M$ supplies all eleven slots within one row of $B$, these slots recover a uniform big entry. The projected pattern for that row has at most $8^{2048a}$ possibilities. With $a\le10$ its chance of appearing is less than $2^{-4095}$. Choose just one such image before observing $z$.

Otherwise only images crossing a row boundary can supply variable entries. For each of the 256 column positions count the number of these slots over the nine rows. The same pivot positions serve all rows. The sum of the ten largest counts, plus missing slots, is at most 78 in every window.

| Block | Ten largest counts summed | Missing | Total |
|---|---:|---:|---:|
| 23 | 28 | 6 | 34 |
| 24 | 68 | 6 | 74 |
| 25 | 68 | 6 | 74 |
| 26 | 67 | 6 | 73 |
| 27 | 60 | 17 | 77 |
| 28 | 61 | 17 | 78 |

[The slot enumeration](controls.py) allows every boundary image to be active. Since $3\cdot78+1<16\cdot16$, this forces $r<16$ outside the counted exception.

Use $p=2$ if an interior row meets the [ordinary live-row test](../frequency/argument.md#counting-low-rank-observations). Otherwise use $p=1$ if any row is live. With no live row the output is zero. In the $p=1$ class only four rows can be live. Any single slot in an interior row has its other ten slots in an adjacent endpoint row. Thus the same counting argument with four in place of nine forces $r<8$. In both cases $r<8p$ by [zeroRankList](Reverse.lean).

For each target use the fixed space $L\cap Z_a$ on the **entire** setup band, of dimension at most $r$. The [sparse functional list](README.md#the-forward-test) can now be fixed before $z$. On the previously charged local good event, any prescribed nonzero slice has joint mass at most $q^{-1024p}$. For $p=2$ use the chosen ordinary interior product. For $p=1$ use a retained half of a live product and the [half-window estimate](../shifts/argument.md#the-boundary-row). This step integrates over the earlier observations. It does not condition the point-mass bound on $t=0$. The list therefore costs less than $2^{-3645}$ per target, including all sparse functionals. Once the list is excluded, use the actual conditional law given $z$.

## No rank left after revealing the target entries

Now assume $d>0$, $w\ge8d$ and $t'=0$. Write $w_0=\dim(L\cap Z_K)$. Since $P\subseteq L+Z_K$ and $L\subseteq P$, subtracting a vector of $L$ from each element of $P$ gives $w=w_0+t$. The rows of $B$ lie in $(L+Z_K)\cap X^*$. For a fixed live mask this is a fixed space. Use its smaller sign dimension $a$.

**High bands.** The low support misses $K$, so projection modulo $Z_K$ is injective on this space. Thus
$$
 2a\le r-w_0=r+t-w\le r-6d.
$$
Consequently $16r>3(9a+17)+1$ by [highCannotFreeze](Reverse.lean). This charges the branch in full.

**Low bands with full active slice.** If $d=h$ then $\dim Z_K=8d$, hence $w=8d$. Now $2a\le\dim(L+Z_K)=r+t$. We also have $8d\le r+t$, $t\le2n$, $n\le d$ and $2n\le d+2$. For $1\le n\le8$ these imply $16r>3(na+17)+1$.

With all nine rows live the pivot count saves another 36 units. The space contains all coordinates of the low band, so include the band's 64 columns among its pivots. A complete eleven-slot image within these positions costs at most 32 units since its digits come from 2,048 field words. This saves one unit relative to eleven separate slots. Each fixed slot saves three. The [independent scan](controls.log) gives savings of at least 44 in every window, including the fixed prefix in block 23. Using only 36, [fullCannotFreeze](Reverse.lean) proves $16r+36>3(na+17)+1$. This also charges the branch in full.

There are at most $60\cdot512\cdot4$ count exceptions across targets, row masks and the four counting steps. Each costs less than $2^{-4095}$. The earlier activation and local row exceptions stay in the original rank reserve. The [combined calculation](bounds.py) uses joint reached mass throughout.
