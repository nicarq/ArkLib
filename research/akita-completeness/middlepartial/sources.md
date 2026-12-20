# Local source comparisons and repeated rows

## Which observations may be used

The quantifiers concern one fixed column. Use prospective earlier proposals before first-pass selection as in [shifts/argument.md](../shifts/argument.md). Choose locations from the input and setup-independent early coins. The source requirements are on the raw setup law, and the nonnegative comparison statistics may discard other observations and unrelated stops. In the claims below all decisions about which locations to expose precede the corresponding exposure. Afterward one may decline a column or retain an unprojected opening. If a good local comparison fails and its probability has not been bounded, keep that column's actual price there.

* **Middle, paired.** Choose $l$ mask blocks. Divide them into $h$ groups. Within each group the $2$ middle inputs in each block use mutually independent uniform sets of 128 field words on that group's local comparison fiber. There are $2l$ selected physical cells overall. Different groups may use different fibers and may repeat cells across groups. No exposure of either low input or the high inputs is required.
* **Middle, separate.** For each middle side do the same for $l$ blocks of that side alone. The two comparisons may be completely dependent.
* **Low.** For each low side choose $b=1$ or $2$ blocks. On its own comparison fiber its selected cells use $128b$ independent uniform field words while the other low and both middle inputs **in those same blocks** are fixed. This last condition allows the arbitrary phase in [the projection proof](moments.md). It does not require independent high coefficients, any joint low and middle moment law, or exposure of the other blocks. The two low sides may use different observations.

These are sufficient conditions, not assertions about every input. An individual live T1 half on its own does not establish the low condition with the three other inputs fixed. A repeated cell in two low exposures is not two independent sources. The high source estimate uses its own original local marginal events, independently of which comparisons above are available.

## An explicit sufficient root condition

Index the root rows from zero. In rows 58 through 1012 allow zero rows and arbitrary repetitions of $V,-V,2V$ for a single nonzero admissible short row $V$. Require all actual entries to be admissible. Outside those row indices impose no condition beyond admission. For each $r=68,\ldots,108$, require some nonzero root row $i$ whose entire run $16768+11i,\ldots,16778+11i$ lies in $[256r,256r+255]$. Each has at least 22 possible complete anchors and these run choices use distinct root rows. The ordinary query is arbitrary.

All identical nonzero rows work. A 41-active-row example takes the first complete anchor in each of the 41 rows and sets its root row to $V$, zero elsewhere. No independence of the 41 corresponding T0 images is available or required. If the root has no active columns beyond index 255, the high-source counts are bounded by $(22,8,15,56)$ by monotonicity in the marked slots of [highcost/geometry.py](../highcost/geometry.py). [controls.py](controls.py) computes the maxima with all rows and all first 256 columns marked.

Use the 2,048-coefficient ring, short-unit fact, two CRT fields and honest shared tape from [shifts/argument.md](../shifts/argument.md). For $q=2^{32}-99$ let $X=V\cdot U$ be the one uniform T0 image. Every S1 row 68 through 108 uses only the T0 digit part and only root rows 58 through 1012. The live cells there read the eleven-slot balanced expansions of $X,-X,2X$ and zeros. Freeze just $X$. The first 256 setup polynomials remain unrestricted if any nonzero column of $V$ lies outside them, by repairing with that short unit. If no such column exists, there is exactly one fixed row constraint, $V\cdot U=X$, in each field factor. No outside T0 image is exposed.

### Moving the missing residue

Fix a list of $s\le10$ target S1 row indices in 68 through 108 that are distinct modulo eleven. We need their products to be uniform given $X$, so it suffices to have independent coefficient rows in both field factors, modulo the frozen constraint if present. Choose any nonzero coordinate $j_0$ of the constraint when present. Choose a slot $a\in\{0,\ldots,10\}$ such that

$$
 j_0\not\equiv16768+a-256r\pmod{11}
 \quad\text{for every target }r.
$$

At most ten residues are forbidden. With no constraint choose any slot. In each target use the selected complete anchor $i_r$ to choose column $j_r=16768+11i_r+a-256r$. The $j_r$ have distinct residues modulo eleven. At column $j_r$, only that one target row uses slot $a$. If present, column $j_0$ uses no slot $a$ in any target row.

In the width-256 expansion of [law/prefix.hpp](../law/prefix.hpp), slot $a$ of one image consists of planes numbered $8a,\ldots,8a+7$. Choose a plane $11g+d$ there with $0\le d\le3$, possible for every $a$. Perturb only the $g$th group of 256 words of the uniform image $X$. For every such word keep its centered integer residue modulo $8^d$ fixed and all digits other than $d$ of each of $X,-X,2X$ fixed. The following count makes this a valid counting argument before conditioning on $X$.

For one centered word write $x=b+8^dt$, $0\le b<8^d$. For each fixed $b$ the values of $t$ are consecutive. At multiplier $u=1,-1,2$, split this list where the centered representative of $ux$ wraps modulo $q$. There are at most $|u|+1$ intervals. Within each, the lower $d$ digits are fixed. The remaining quotient advances by $u$ per step. Holding all digits above $d$ fixed partitions an interval of length $L$ into at most $|u|L/8+2$ consecutive pieces by the balanced radix-eight quotient. On a piece digit $d$ is affine with slope $u$ in $t$. The common refinement of the three interval partitions has at most the sum of their counts, hence at most

$$
 q/2+14\cdot8^d\le q/2+14\cdot512
$$

pieces over all $b$. Every place except the chosen plane stays fixed on each piece. This argument allows different fixed offsets in the three centered expansions, including wraps.

On a product of 256 pieces the varying part of slot $a$ has the form $u Z$ with $Z$ the polynomial on those 256 consecutive exponents carrying the $t$ coordinates. Distinct $t$ vectors give distinct $Z$ in either field factor, since after removing the common monomial the degree is below 256, and coordinate differences are strictly less than $q$. In the selected minor only the $s$ diagonal target entries vary, with slopes the nonzero multipliers of their complete anchors. If there is a frozen constraint, append its row and column $j_0$. The determinant has degree $s$ and leading coefficient the product of the slopes times the nonzero entry of the constraint when present, up to sign. Consequently at most $s$ vectors on this product of pieces give a zero determinant in each field factor.

This proves the conditional product comparison off a raw exception. It does not condition the final response experiment on observing $X$. The determinant count is performed over the uniform image before freezing it, then each nonnegative projection statistic drops restrictions on the unused observations on its own local fiber.

### All physical placements

For channel $v$ and mask block $b$, write $1024b+v-15808=128x+t$, with $0\le t<128$. The T1 cell reads 128 distinct words from half $2\lfloor t/16\rfloor+(t\bmod2)$ of product $x$, using one radix-16 digit per word. This is the forward placement of [middlecost/middle.md](../middlecost/middle.md). In column $j$ the low channels are $r,r+512$ for $r=171j\bmod512$, and the middle channels $m,m+512$ for $m=171(j-1)\bmod512$.

Across blocks 24 through 28, the middle pair uses ten rows of step four, all distinct modulo eleven, from 68 through 108. For low comparison, choose the lexicographically first pair of blocks among those five for which all eight rows of the four channels are distinct modulo eleven. [controls.py](controls.py) constructs the forward map of all 5,120 cells and checks 212 columns with two valid choices and 300 with five. Freeze the other six products on this eight-product fiber when comparing two selected low cells. The same eight products work for either side. For a single exposure take just the first block of that choice. The low and middle comparisons do not have to hold on a joint 18-product fiber.

Across 512 columns use two target lists per column and two fields. The extra reached exceptional mass is at most

$$
 (251/250)\cdot512\cdot2\cdot2\cdot10
 \left(\frac{q/2+14\cdot512}{q}\right)^{256}<2^{-240}.
$$

The fee reserves $2^{-220}$, so all columns in this class can use the replacement without leaving these rare failures in the residual. Such a reserve covers only a proven exception. For general fixed inputs use the actual prices where the required comparisons have not been shown.
