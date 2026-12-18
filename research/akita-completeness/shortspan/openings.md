# Four coordinates suffice for the opening moments

Work in the [fixed input and query experiment](../response/response.md#experiment). All indices start at zero. A block of the physical witness $S_2$ consists of 1,024 points of $R_{128}$ over $F=\mathbb F_q$, $q=2^{32}-99$. The [partial opening](../excess/argument.md#experiment-and-notation) uses the same ten uniform $K=\mathbb F_{q^4}$ coordinates in every block. All arguments here precede L2 selection. The event $I$ means reaching the L2 search.

The following root conditions suffice for this calculation alone.

* In each of blocks 0 through 11, at least one active root row $i$ supplies **six** low planes in one row of $S_1$. Specifically, among $16768+11i+\ell$ for $0\le\ell<11$ there are at least six addresses $256r+j$ with common $r$ and $\lfloor3j/64\rfloor$ equal to the desired block. Active means that the corresponding row of the root digit matrix is nonzero.
* Some root column 43 through 169 and some root row 990 through 1011 are active. These are the two boundary conditions of the [spanning test](../response/prices.md#the-spanning-class).

The [enumeration](openings.log) finds at least 84 eligible rows per block for the first condition. Thus 941 active root rows suffice for that condition. Even one active residue class for a root periodic with period dividing eight supplies an eleven-slot anchor in every block. Each block is tested separately. A sufficient count for the first condition alone says nothing about the two boundary checks or the rank hypotheses of [the other estimates](README.md).

## Why four columns work

The [earlier Fourier calculation](../excess/argument.md#the-shared-point) compares a test of the opening on any independent set of coordinate columns with the uniform field law. The columns are the ordinary scalar coordinates of $e_k(s_h-s_0)$ for $h=1,\ldots,1023$ and the four basis elements $e_k$ of $K$. Here $s_h$ are the points of that block. It suffices that **each subset of at most four columns** is independent, because each monomial of the first four powers of the centered digit energy uses at most four indices, counting repeated occurrences only once. The comparison may use a different projection for each monomial.

In detail put $D=\sum_i w_i(d_i^2-43/2)$ with $\sum w_i=224$, $\sum w_i^2=416$ and $d_i$ the indicated digit of the opening. At degree $s=1,2,3,4$ the sum of the absolute errors is at most $(9/q^4)(224\cdot1200)^s$. This follows by expanding before comparison and applying the [one-digit Fourier bound](../excess/argument.md#the-digit-spectrum) to each factor. The reference moments reassemble as those of **one** vector of independent uniform field coordinates. Consequently the [signed third moment argument](../score/digits.md#the-sign-of-the-opening-correction) still gives
$$
 c=4816,\quad |\mathbb E D|\le .001,\quad
 \mathbb E D^2\le n=157353,\quad 0\le\mathbb E D^3,\quad
 \mathbb E D^4\le3n^2 .
$$
No twelfth moment comparison is used. In particular this proof does not give uniformity of all the coordinates.

## A small binary test before packing

Choose one anchor as above and $h\ge6$ of its slots. Each low plane contains 16 consecutive logical cells of length 128 entirely inside the block. Use the $16h$ logical cells as rows of a matrix. Its columns have 32 singleton groups and 48 pairs under [packing](../law/prefix.hpp#L32). A pair $(x,y)$ becomes $(x+y,y-x)$.

For each set of at most four groups, require **all** input columns in those groups to be affinely independent in the column test. This means linear independence after subtracting a fixed row from each of the other rows. Test it modulo two. A failure makes some nonzero binary linear combination of columns constant down all $16h$ rows. There are at most
$$
 N=\sum_{a+b\le4}\binom{32}a\binom{48}b3^b-1=37,373,988
$$
possible nonempty binary combinations. A nonzero minor modulo two is nonzero over the rationals. Over the rationals the blockwise packing is invertible, so **any four or fewer physical columns** also have full rank after differencing. For $d\le4$ take a nonzero integer $d$-minor of these physical columns. Its absolute determinant is at most $d!32^d\le25,165,824<q$ because every packed entry lies in $[-16,16]$. Thus it remains nonzero in $F$. This argument uses the small physical minor only after packing. Packing modulo two can identify the two outputs of a pair.

The differences between these rows lie in the span of the full opening differences even if the chosen base row is not $s_0$. The basis element $e_0=1$ already gives the needed rows.

## One active image and one mask

Use one prospective draw at L0 and L1, then transfer back to the selected draws. Fix the setup-independent L0 coins, keeping its pass where needed, and fix all L1 masks except $m_r$. An active $T_0[i]$ is marginally uniform on $R_{2048}$ since one nonzero short root entry is a unit. Other images may even coincide with it. At the selected positions the [integer L1 response](../foldlaw/argument.md#which-response-digits-are-available) is
$$
 Z_j=m_r(X^{16}) S_1[r,j]+\mathrm{offset}_j.
$$
The offset can depend on the entire setup. At fixed tape it is independent of the chosen mask. The low balanced radix-16 digit has the same parity as $Z_j$ on a pass. Use parity of the integer sum on all prospective draws when bounding this necessary condition. There is no field wrap.

The eleven radix-eight digits of a raw word, in order, have independent fair parities under a comparison grid of $2^{32}$ consecutive integers containing the centered field interval. For each $0\le j\le10$ the parity is binary bit $3j$ plus a function of the lower bits modulo two. Indeed a balanced step updates $x$ to $\lfloor(x+4)/8\rfloor$. This triangular map is a bijection on those eleven bits when the other bits are fixed. The top digit only needs bit 30. Restricting all 2,048 words to the field costs density
$$
 \rho_0=(2^{32}/q)^{2048}.
$$
The eleven 2,048-word slots rearrange the eleven planes of eight groups of 256 words without duplicating positions. Thus the chosen $h$ parity slots are independent binary strings on the comparison grid.

Fix a nonzero column combination $u$. Modulo two, signs and wrap signs disappear. At fixed tape the vector of $16h$ selected response parities tested against $u$ is an affine function of the 128 support bits. Its linear part $A_u$ uses only the chosen anchor slots. The actual uniform support has $2^{98}$ distinct values. For either constant vector the set of successful supports is contained in a translate of $\ker A_u$. It has at most $|\ker A_u|$ elements even if the translate was chosen after seeing the tape. See [fiberCount and countOverTapes](ShortSpan.lean). Taking this bound **before** the grid comparison removes every offset.

## Counting the expected kernel size

For a binary support difference $D$ work in $\mathbb F_2[Y]/((Y+1)^{128})$. If $D\ne0$, set $d=128-\operatorname{ord}_{Y+1}(D)$. There are $2^{d-1}$ such differences. Split one 2,048-word slot into 16 lanes of length 128 by the residue modulo 16. Choose a nonzero lane of $u$. Its eight binary entries have a nonzero filter of degree at most seven. On that lane the output tests on the 16 cells are shifts by $8t$ of the product of the filter with the support difference, up to reflection and a monomial. To see this, the tested indices are $128t+16j+a$ with $0\le j<8$, so in lane $a$ the output indices are $8t+j$. Pulling convolution back to the input reflects the mask. Reflection preserves the order at one.

The product has order $v\le\min(128,128-d+7)$. Its shifts span a space of dimension $\lceil(128-v)/8\rceil$. In fact the span of $1,Y^8,\ldots,Y^{120}$ also has basis $(1+Y)^{8t}$ for $0\le t<16$, by the triangular change in powers of $Y^8$. The nonzero products with this basis have distinct orders $v+8t<128$. Thus at least $\lfloor d/8\rfloor$ independent constraints arise on that lane. Other lanes can be fixed. Multiplying the probabilities over the $h$ distinct slots on the grid, the expected kernel size is bounded by
$$
 \rho_0\left(1+\sum_{d=1}^{128}2^{d-1-h\lfloor d/8\rfloor}\right).
$$
The one counts the zero difference. The probability of some failure in a block is bounded by this expression times $2N/2^{98}$. The [finite checks](openings.py) include all nonzero masks and filters at two smaller dimensions. The [offset control](controls.py) lets the right-hand side depend on the input.

## All 30 blocks

For blocks 16 through 28 use the earlier [live-half calculation](../shifts/argument.md#from-a-live-half-to-a-partial-opening-charge). A live half gives full rank outside its stated exception. With no live half the whole block vanishes and the upper center and moment bounds still apply, taking $D=0$. An active root column in 43 through 169 produces a live half in block 15 except for the [L0 cancellation](../fifteen/argument.md#root-conditions-that-suffice) of mass at most $2^{-128}$. An active root row in 990 through 1011 makes row 108 live, with its last half in block 29. Charge the previous half exceptions once, with $218(2^{-290}+2^{-451})<2^{-279}$.

Sum over the 12 response blocks and these exceptions, then multiply once by $251/250$ for the [first-passing draws](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2). At $h=6$ the joint probability of $I$ and a failed required projection is below $5.249\cdot10^{-10}$. Reserve $10^{-9}$. Five slots fail this numerical reservation.

The remaining blocks 12 through 14 occupy columns 96 through 119. Charge their 24 opening cells at **14,336** each and set their deviations to zero. Conditioning on those actual opening values could change the distribution of the common point in the other 27 blocks. The [new prices](cost.md) avoid that conditioning.
