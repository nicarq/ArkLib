# Where the random digits come from

## Layout and scope

Use the [300-image classes](../unseen/argument.md#claim-and-scope) and the [corrected schedule](../reference/README.md#correction-to-the-root-response). The root digit matrix $M$ and the ordinary query are fixed independently of the ideal tape and proposal draws. Use one prospective draw per earlier search, keep the L0 response pass where needed, and charge selection at the end. Work over $F=\mathbb F_q$, $q=2^{32}-99$, with $R=F[X]/(X^{2048}+1)$. The [two field factors](../retained/argument.md#scope) use $X^{1024}=\pm\sqrt{-1}$. A nonzero short slot projects nontrivially in both.

For the estimate of **one** middle character, first bound the unused factors in the [absolute product](average.md) by one. We need only selected T1 digits. Expose $T_0=MU$ and fix the setup-independent coins supplying the L0 response. No B0, D0, binary products or other T1 measurements are needed for the selected rows. The first 256 tape entries can vary freely while preserving $T_0$ because the columns from 1,408 onward span all columns. They repair the variations without touching these 256 entries. Hence the selected T1 values are uniform when their $S_1$ rows have full rank in both factors. Other terms can use other observations.

Number the pair of physical middle cells $r,r+512$ for $0\le r<512$. Cell $r+512i$ in block $b$ reads the T1 row
$$
 x=\left\lfloor(1024b+r+512i-15808)/128\right\rfloor .
$$
Each cell uses a single balanced radix-16 digit from each of 128 different words. Choose the following blocks.

| $r$ | Seven early blocks | Five late blocks |
|---|---|---|
| 0–447 | 16–22 | 24–28 |
| 448–511 | 15–21 | 24–28 |

[layout.py](layout.py) checks all placements, including both sides of the boundary. The fourteen early rows are consecutive in steps of four within 0–59. They use the six radix-eight digits of L0 responses. The ten late rows are in 68–108, consecutive in steps of four with distinct residues modulo 11. They contain only digits of $T_0$. Row 109, which includes the nonlinear suffix, is never used.

## Periodic inputs

Keep the [period, rank and four active anchor requirements](../unseen/argument.md#claim-and-scope). The early rows read a repeating string of length 30, from five consecutive response positions with six slots each. Consider this string as a vector in either field factor. Take the span of all rotations by multiples of two and quotient out the two-periodic vectors, meaning the dimension of the image in that quotient. Call the smaller of the two dimensions $D$. The extra hypothesis on a passing L0 draw is $D\ge8$.

There are fifteen rotations. Advancing by four rows moves by $4\cdot256$ positions. This generates the same cyclic group as moving by two. Any eight consecutive rotations in this order are independent modulo the two-periodic vectors when $D\ge8$. Otherwise the first dependence gives a recurrence expressing all later rotations using at most seven predecessors in the quotient.

A sufficient **root condition** makes $D\ge8$ automatic except for a small mask event. Suppose the active columns modulo five are contained in two cyclically adjacent residues. Choose one active column. Its L0 response vanishes on a pass with probability at most $2^{-128}$ by the [one-mask unit argument](../fifteen/argument.md#root-conditions-that-suffice). On every other passing draw some short digit is nonzero in both factors. In one of the two parity subsequences of length fifteen the nonzero positions lie in a cyclic interval of length at most six. Its first ten translates by one are independent. Shift the first nonzero entry to zero, then use the successive first nonzero coordinates as pivots with no wrap at the right edge. Removing the constant line in that subsequence loses at most one dimension. Thus $D\ge9$. The condition is on the root's base-128 digit positions. It allows every original witness coefficient to be nonzero.

For the late rows the [rotation span](../unseen/argument.md#step-1-entropy-in-t1) has dimension at least six in both factors outside mass $2^{-4083}$. The step $4\cdot256$ again generates the same rotations of the length-$11p$ string as the original step 256, for $p=1,2,4,8$. Thus six consecutive late rows are independent by the same recurrence argument.

Split the seven early blocks into the first four and the last three. Pair these groups respectively with the first two and the last three late blocks. Each group uses at most eight early rows and six late rows. To check independence within one group, any linear combination of early rows equal to a combination of late rows gives a common sequence of length 256 with periods 30 and $11p$. Its first 30 entries must be invariant under translation by $11p$ modulo 30, since $30+11p\le256$. Hence the sequence has period $\gcd(30,11p)=\gcd(30,p)$, which divides two. Independence in the early quotient then kills the early coefficients. Late independence kills the others. The two groups each have a uniform joint law separately. We use Cauchy–Schwarz between them.

For periodic roots outside the sufficient root condition, use the [conditional price rule](prices.md#when-the-early-rank-is-low) on $D<8$. [cases.py](cases.py) calculates $D$ on a recorded draw by counting the nontrivial fifteenth roots at which either parity polynomial is nonzero. In each factor the subfield generated by $T=X^{256}$ has $T^4=\pm\sqrt{-1}$. The code finds a primitive fifteenth root inside this degree-four field and checks its order. Grouping coefficients by their residue modulo 256 gives the test in that subfield. Diagonalizing the cyclic shift over the field identifies the orbit dimension with the number of nonzero frequencies. The constant frequency is discarded. The recorded value makes no assertion about other draws.

## Repeated bands and two row types

Take the [two concrete matrices](../response/fixture.py) with the original opening restrictions, including $E_0=0$ for the two-type matrix. In both cases all ordinary columns agree, except that column 1,408 can differ for the two-type matrix. Let $Z$ be the common integer response for those ordinary columns. Its coefficients occur only at multiples of 32. All masks have coefficients of magnitudes one or two, and the row multipliers are in $\{-1,1,2\}$. The integer sums have magnitude at most 4,096, with no field wrap.

On a pass write the six balanced digits of $Z$ as polynomials $z_0,\ldots,z_5$. The repeated string of six slots gives three early row types, related by rotations of two positions. These three templates have rank three in each factor unless all coefficients of $Z$ are divisible by three.

To see this, split the six slots by parity. A rank loss means that the two three-slot polynomials vanish at a common cube root of unity in that factor, by diagonalizing the three-cycle. At one, both sums of three slots vanish as integer polynomials by shortness. Recomposition gives zero modulo three since $8^2\equiv1$.

At a nontrivial cube root write one triple as $(a,b,c)$. Multiplying the two conjugate evaluations gives
$$
  a^2+b^2+c^2-ab-bc-ca=0
$$
in the factor. Each product has at most 64 terms per coefficient on the stride-32 support. Each digit has magnitude at most four. The reduced polynomial therefore has coefficients of magnitude at most $6\cdot64\cdot16=6144$. As $2\cdot6144^2<q$, vanishing in one factor implies vanishing in the integer negacyclic ring. There, put $u=a-c,v=b-c$. The equation $u^2-uv+v^2=0$ forces $u=v=0$. Indeed $1+X$ has quotient field $\mathbb F_2$ in this ring. Cancel common powers and reduce. No nonzero pair in $\mathbb F_2$ satisfies the equation. Cancellation terminates for a nonzero input since the ring is a domain by Eisenstein after translation, and multiplication by $1+X$ has absolute norm two. Both parity triples are constant, and $1+8^2+8^4$ is divisible by three. See [the recomposition and sign lemmas](Rotation.lean).

Fix every L0 mask except one, and the positions and magnitudes in that mask. There are 41 independent signs. Each changes a distinct coefficient by a nonzero amount modulo three, so at most one sign string produces divisibility at every position. This costs $2^{-41}$ before transfer. The [small controls](controls.log) include actual rank losses for the six-digit encodings of $-63$ and $4161$.

## A joint projection allowing repeated rows

For these two matrices fix the first six tape entries as well as $T_0$. Column 1,408 changes slots 0 through 5 of early row 33 only, since $6\cdot1408=33\cdot256$. Thus each early T1 input to the estimate is one of the three common template products plus a fixed offset. The offset is allowed to depend on the fixed setup observations. Columns 6 through 255 still admit the late repairs above.

We need the three common products together with ten late products. For late row $x$ the slot-zero columns satisfy $j\equiv16768-256x\bmod11$. Choose ten pivot columns, one per residue so obtained. The remaining residue offers every class modulo six among columns 6–255. Select three columns there giving an invertible early minor. The choice can differ between field factors. None contains slot zero of a late image.

Use the [common perturbation](../slices/collisions.md#two-types-and-repeated-bands). In the repeated case the raw image types are $-X,X,2X$ for uniform $X$. In the two-type case they are $X,X+Y$ with $Y$ fixed and $X$ uniform. This holds with the first six tape entries fixed. We count the exceptional mass **before** fixing $T_0$, holding all but the first 256 words of $X$ fixed. On each coordinate partition into at most
$$
  N=2(\lceil q/8\rceil+2)+\lceil 2q/8\rceil+4
$$
pieces, as in the cited calculation. Inside one product of pieces only the lowest planes change. They lie in slot zero and change by a common degree-below-256 polynomial times the nonzero type slope. The determinant of the thirteen selected columns has degree ten in this perturbation. Its leading coefficient is the early minor times the product of the ten slopes, up to sign. The projected perturbation distinguishes all its inputs. There are at most ten roots per product of pieces. The union over two factors and 512 pairs costs at most $512\cdot2\cdot10(N/q)^{256}<2^{-240}$.

Outside this exception the thirteen underlying T1 products are jointly uniform on their local fiber. Each cell side of the seven early blocks uses a given template at most three times, since advancing a block increments the row by eight. The two cells within a block use different templates. Even with a translated copy at row 33, the raw words entering one site are independent, while dependencies across sites must be retained. The [moment calculation](average.md) counts those uses explicitly. The combined extra rank loss is below $2^{-40}$ before selection. Reserve $2^{-39}$ after transfer.
