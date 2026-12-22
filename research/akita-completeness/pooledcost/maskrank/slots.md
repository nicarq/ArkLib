# A count using eleven adjacent slots

Fix a row and its chosen native label as in [the layout log](response_rank.log). The eleven big slots are the [digits of one native product](../../moving/history.hpp#L119) of 2,048 scalar words. They are outside all four of the discarded address sets. The only distributional input for this count is that this **one** product is uniform. Activity gives this by [shortness](../../retained/argument.md#scope). The test precedes all restrictions on the setup.

## Generators and pivots

Work over $R_e=F[X]/X^e$. In a matrix pick an entry of least valuation, permute it to the first position and scale by a unit so it equals $X^v$. This divides every entry, so invertible row and column operations clear its column and row. Repeat in the remaining rectangle, stopping when all entries vanish. Thus the minimum numbers of generators of the row and column modules are the same. Each is the number of nonzero diagonal entries. Indeed for either module M the dimension of $M/XM$ over F is that number in the diagonal form. A basis of the quotient can be lifted from any given generating set and generates M, since $M=N+XM$ implies $M=N+X^jM$ for every j if N is a submodule. Use $X^e=0$. The F-dimension of the subspace killed by X also equals this number, by rank-nullity on M. Hence any submodule of a g-generated module here needs at most g generators, as does any image.

Use $e=16$, with integers $0\le g\le10$ and $g<b\le t\le31$. Fix b linearly independent vectors $x_i\in F^t$. In the $b\times11$ matrix each row is the image of one vector under the single-label restriction of $B_r$. The column for slot j has coefficients
$$
   \sum_{a=0}^{t-1}x_{i,a} S_{r,j,2047-16a-l},\qquad
             1\le i\le b,\quad 0\le l<16 .
$$
Here j indexes the eleven slots within that row. If its row module needs at most g generators, some g of its columns generate the rest, padding the set as needed. Choose those columns first. Conditional on them, each remaining column must lie in one fixed F-subspace of dimension at most $16g$ inside $F^{16b}$. The displayed linear map on the $16t$ digits is onto, by independence of the b vectors for each l. Thus there are at least $16(b-g)$ independent scalar constraints per remaining column, identical across the columns.

Use the same order in each remaining column, revealing larger a first, breaking ties by l. Select $16(b-g)$ independent equations and eliminate with pivots **last** in this order, so each pivot digit is determined when reached. These pivot locations are identical in all $11-g$ columns. Their selection uses the first g columns only.

## The two top layers

In the complete centered grid $[-2^{31},2^{31})$, write each word as ten lower radix-eight digits and one top digit by [the actual rule](../../law/prefix.hpp#L11). The lower digits are independent uniform in $[-4,3]$. Each assignment fixes a signed sum L of magnitude below $8^{10}$. The top digit is uniform in $\{-1,0,1,2\}$ when $L<0$ and in $\{-2,-1,0,1\}$ otherwise, since $2^{31}=2\cdot8^{10}$. The sign of any nonzero lower sum is that of its highest nonzero digit. The q-word law has density at most $(2^{32}/q)^{2048}$ relative to this grid.

The columns touch only the last two 256-word pieces of each slot, since $t\le31$. Their word groups and digit layers are the quotients and remainders of $8j+6,8j+7$ on division by 11, for $0\le j<11$. There are only two pieces in layer 10.

* The earlier piece of slot 6 uses group 4. The only other visible layers there are 2 and 3 in slot 5.
* The later piece of slot 10 uses group 7. Layer 9 in that slot is exposed earlier when present. The only other visible layers in this group are 1 and 2 in slot 9.

Define a reference law with the same independent visible lower digits. For each visible top digit sample its conditional law given just the lower digits visible **in its own column**. Use independent randomization for the different words. The eleven columns are now independent. Within each column every lower digit has conditional atom $1/8$ at its exposure, since the only lower digit which can also affect a visible top in its own column comes first, if visible. Every top has conditional atom at most $1/4$.

To compare the actual complete grid with this law, condition on all visible lower digits. In group 4 coupling the unseen lower digits shows that conditioning also on layers 2 and 3 can affect the sign probability by at most $8^{-6}$, since layers 4 through 9 must vanish. In group 7 the corresponding layers 3 through 8 must vanish. If layer 9 is prescribed nonzero, the sign is fixed in both laws. Otherwise either sign event, negative or nonnegative, has reference probability at least $3/8$ by using the highest free digit. This includes the case of an unobserved layer 9. Consequently each actual conditional top probability is at most $1+4\cdot8^{-6}$ times the reference value, also at the two possible endpoints of the alphabet. Words are independent under both conditional laws and at most 512 top digits occur. The [density check](response_rank.py) gives a total factor
$$
 (2^{32}/q)^{2048}(1+4\cdot8^{-6})^{512}<2 .
$$

For each fixed $(a,l)$ at most one of the eleven positions is in the top layer since 8 is invertible modulo 11. Thus the reference cost of all pivots at that location is at most $2^{1-3(11-g)}$. Multiplying conditional probabilities in exposure order, accounting for the density and taking the union over the g chosen columns gives
$$
 E(g,b)=2\binom{11}g\,2^{-16(3(11-g)-1)(b-g)} .
$$
The choice of the g columns here is a union of fixed cases. The computation neither conditions on the matrix event nor requires independent labels.
