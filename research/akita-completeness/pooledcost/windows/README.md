# Early responses on their actual 128-word windows

Use [historymass/README.md](../../historymass/README.md) § Experiment and [pooledcost/law.md](../../pooledcost/law.md). The request and ordinary query are fixed before the ideal tape and coins. Use the 73,231-byte direct schedule, repeated addresses, fresh distinct labels, unchanged stopping and selection. Write
$$
 D_* = 10^9\mathbb E[1_{R_2} D]
$$
with D exactly as in [residualrank/response.md](../../residualrank/response.md). This means taking the mean over one common set of L2 masks and its one opening point at a prefix **before** subtracting the credit and taking the positive part. Keep the multiplier including its zero branch.

The [sixth-moment argument](../sixth/README.md) gives 46,657 billionths with A alone. Additional rank information on short windows can give a smaller charge. In particular, 16 dependencies among whole products are compatible with an upper bound of 7,922 billionths. A different [local calculation](local.md) applies even to some inputs with no tail support. All claims below retain the original 73,231-byte proof and are conditional on the stated hypotheses on M or the masks.

## Grouping window tests

Use conditions 1 and 2 of [the full-rank inputs](../../fullcost/inputs.md) as fixed hypotheses.

* **A.** The $1024\times2560$ root digit matrix M over $R=\mathbb F_q[X]/(X^{2048}+1)$, $q=2^{32}-99$, preserves both ranks on columns $[1408,2560)$. The sum of deficits of its two ranks from 1024 is at most 47.
* **B.** For each $0\le c<256$ the 44 labels i satisfying $256r+c=16768+11i+u$, $0\le u<11$, have independent M rows in both degree-1024 factors. For rows $r=65,\ldots,108$ let h sum the two rank gains from T0 labels wholly in r over all labels touching earlier rows. Require $32h>6r$.

Full row rank on that tail implies A and B. There is no hypothesis on E0 or the query. Under A and B alone, **$D_*\le 6,751,536$**, even if early response rows vanish or repeat. Stronger estimates permit the following mask-dependent test. E is the first 60 rows of S1, determined by a prospective passing L0 mask value. For each $s\in\{0,4,5,6,7\}$ use the seven edges starting at $r=s+8i$, $0\le i<7$. An edge reads rows $r,r+4$. In each list retain any n edges and partition them into at most k groups. For each group separately require surjectivity of
$$
 (U_c)_{c<256}\longmapsto
   ([X^a](E_r\cdot U))_{r\,\text{in the group},\ 0\le a<128}.
 \tag{1}
$$
Here a group's rows include both endpoints of each edge. No relationship between groups or between lists is needed. Call this condition $G(n,k)$. Test only 35 distinct edges. Any finite choice depending on M and the passing mask value is permitted.

| On passing L0 masks | Upper price in billionths |
|---|---:|
| No early test | 6,751,536 |
| $G(4,1)$ | 339,840 |
| $G(5,1)$ | 28,850 |
| $G(5,2)$ | 81,548 |
| $G(6,2)$ | 15,162 |
| $G(6,4)$ | 55,603 |
| $G(6,5)$ | 90,540 |
| $G(7,7)$ | 57,720 |
| $G(7,1)$ | 7,921 |

The last line uses a live half in each block as explained below. With all seven edges in every list, their endpoints alone supply those halves. Prices apply after fixing the mask value and averaging setup and later coins with their original laws. Some entries are superseded by the estimate under A alone. The table also gives bounds on $D_*$ if the indicated condition holds at every pass.

For a chosen price L and the fallback H, let p upper bound the **joint raw one-draw mass** of L0 passing and the chosen test failing. Then
$$
 D_*\le L+(H-L)\frac{251}{250}p. \tag{2}
$$
One may take the cheapest available price separately at each mask value. For example, allowing any of $G(5,2),G(6,5),G(7,7)$, a joint raw failure bound 0.00128 suffices to put D alone under 100,309. This is a sufficient threshold. No such probability is asserted for arbitrary M. Under A, [repairclass/README.md](../../repairclass/README.md) separately gives $10^9\Pr[H_3]\le3,704,842+D_*$. The 100,309 in [residualrank/response.md](../../residualrank/response.md) covers three terms together. These calculations do not assume the other two vanish.

## Why projected windows suffice

An S2 channel $w=v$ or $v+512$, $v=171(j-d)\bmod512$, has $1024b+w-15808=128r+t$ in the T1 section. It uses one digit from each of the 128 words at native half $2\lfloor t/16\rfloor+(t\bmod2)$. This is the actual address permutation in [fullrankearly/README.md](../../fullrankearly/README.md) § Which channels are covered. For a fixed j and plane d the same t works in every selected block and both channels. The early blocks start at $16-1_{v\ge448}$ and run for seven blocks, giving exactly one of the five lists. Multiplying every input variable in (1) by a common invertible monomial rotates the outputs with the negacyclic signs. Thus the onto test at the origin is equivalent to the test on any of these common windows. This uses a bijection of the free setup coordinates. It makes no invariance assumption about the mask distribution.

Using the constant term pairing on R, failure of (1) is equivalent to a nonzero tuple of polynomials $A_r$ of degree below 128 with $\sum A_r E_r=0$ in $R^{256}$. Indeed the dual multiplier for each window is a combination of $X^{-a}$ times a common monomial, and reversing the 128 exponents clears those negative powers. Full row rank of a group in **either** factor suffices. Hold the opposite component fixed and vary the surjective one. It gives arbitrary coefficients at a contiguous interval of length 128, as the paired indices modulo 1024 are distinct.

For an individual edge, failure therefore requires every two-column minor to vanish on both factors. Each negacyclic integer minor coefficient has magnitude at most $2\cdot2048\cdot4^2<q$. Thus all such minors even vanish over $\mathbb Z[X]/(X^{2048}+1)$. This consequence alone is insufficient to certify failure. For example, if $E_{r+4}=X^a E_r$ with a unit entry in $E_r$, the two products are dependent in both factors. The simultaneous windows are still uniform whenever $128\le a\le1920$, since they read disjoint coordinates of a uniform product. Outside that range the windows share a coordinate up to sign and cannot be onto. Equal endpoints fail this joint test. A missing endpoint also prevents surjectivity. The examples below implement these alternatives using actual response digits.

Under A, arbitrary changes below address 1408 can be repaired on the tail in each factor. Hence given $T_0=MU$ the first 256 setup entries are free. Rows through 108 are fixed given T0 and earlier independent coins. By [fullrankearly/README.md](../../fullrankearly/README.md) § Adding the remaining rows, condition B gives a gain on both signs for every row 65–108 over **all** previous rows with selected loss below $2^{-94}$. The count $8^{2048r}q^{-1024h}$ uses only an upper bound r on the earlier span. This gain makes every needed late tuple surjective on the kernel of the whole earlier response vector. The affine projection therefore gives (1) jointly with ten late cells conditional on T0. The same late rows give the two-block low comparison with eight distinct rows, and its high-plane analogue, by [fiveactive/moments.md](../../fiveactive/moments.md). Compare only the cells on the selected blocks required by [middlepartial/sources.md](../../middlepartial/sources.md). No other setup-dependent observations are held fixed. Each individual omitted early product through row 108 is either zero or uniform by the short unit property.

The accepted `PooledCost.NativeWindows.combine` and `.projection` check the surjectivity and exact finite uniform-sum identity for an onto early map and a late map onto on the early kernel. Take A in that lemma to be the free additive setup space, B and C the two coordinate arrays. The same argument works after translating by fixed outputs.

## Restoring the mask and the original prefix law

The L0 coefficient predicate is determined by M and its prospective masks, independently of setup. Reserve those draws in advance. If a value c has one-draw probability $q_c$, let
$$
 w_c=q_c1_{\rm pass}(c)\sum_{i<4096}(1-p_0)^i,
$$
where $p_0$ is the L0 pass probability. This is a subprobability of total mass at most one and $w_c\le(251/250)q_c$ by [carry/argument.md](../../carry/argument.md). On the resulting upper experiment, for each c keep setup and all subsequent fresh coins at their original laws. Keep actual L1 selection and use its one-draw upper density on the required nonnegative tests. Any additional earlier stop can only remove nonnegative mass. The argument is uniform over a selected index where needed, using independence at fresh labels. It does not condition the setup on rejected draws. In particular conditioning on a fixed L0 value in this upper experiment costs no further inverse probability. The same $251/250$ bound on the remaining L1 transfer is conservative.

The local T2 comparisons in [repairclass/comparison.md](../../repairclass/comparison.md) and [repairclass/opening.md](../../repairclass/opening.md) apply here. In block 15 use the branch test on the actual first five S1 rows, including the proof when all five vanish. This removes any need to apply a cancellation probability after fixing c. The other cases use T0 and L1 or setup observations with c held fixed. Keep the whole-output versions of all ten block-29 comparisons. All restrictions and possible overlap weights give unreweighted submeasures with mass lost paid separately.

For the price of the resulting reached distribution at c use L on the good branch, H otherwise. Sum with weights $w_c$ and apply $\sum_{\rm bad} w_c\le(251/250)p$ to obtain (2). `PooledCost.NativeWindows.selected` proves exactly this finite implication for the original `Reached` and `expected` with a supplied splitting inequality. Its `.two_groups` corollary uses the coarser L=91,500 and H=6,916,000 and checks the stated cutoff. The physical splitting and pricing arguments are written.

## Pricing changes under A and B

Use [the spread argument](../spread/proof.md) throughout with the following replacements. Its equations (1) and (3) follow from `PooledCost.ImageSpread.price` and the four-word hinge estimate. Thus from a positive upper comparison $\mathbb E_{\rm proposal}P\le\sum_j W_j(s'_j+\beta z_j)$ we use
$$
 D\le\frac{\gamma m(x_D)}g\sum_j W_j[s'_j+\beta(z_j-1)_+],
\qquad \gamma=200/199,\quad\beta=37/25000 .
$$
Keep its cap, center and $g=512\cdot10^9-(3/5)509958579976$. The groups relevant to this calculation are the 29 image blocks of ten outputs and ten whole singletons of block 29. Use `pm.weights(i,False)` and `pm.norms(0,True)` even at columns below 32. For lost mass the legacy guard allowance with four split singletons is conservative and retained. All constants use $\tau=201/200\ge(251/250)(2^{32}/q)^{44\cdot512+24\cdot128}$.

**Grouped phase.** Use the same middle and high plane choices and the same 12 middle-selected blocks for the high quadratic. Discard unused early factors by modulus at most one only in the carried Fourier estimate. On each plane let L denote the late product, $F_i$ the early product in group i, and $G_b$ one retained low factor on a one-sided monomial. Average the four $G_b^{4s}$ by the old arithmetic-geometric bound when allowed. For each summand at order s, use Hölder **between groups**. With $Z=L^sG_b^{4s}$, or $L^s$ without that improvement,
$$
 \mathbb E\left[Z\prod_{i=1}^k F_i^s\right]
 \le\prod_{i=1}^k(\mathbb E[ZF_i^{ks}])^{1/k}.
$$
Pad with empty groups. On each term use the 44-label low comparison of [fullcost/estimates.md](../../fullcost/estimates.md) and the conditional T1 comparison at fixed T0 as in the spread proof. The low comparison has $2^{-134}$ additive error before the stated density, and applies only when averaging all L2 masks and the monomial is supported on one channel. Condition on the original setup before averaging the L1 masks and bound the other factors by one in absolute value. The error is upper bounded by a function of T0 alone, so T1 is priced conditional on T0 before dropping the good indicator. No assertion of independence between the low input and T1 is needed.

With $m=a+b$ distinct nonconstant sites and $a\ge b$, a digit in the independent grid of a group is read at most $2a$ times. Thus use `book.phase(m,a,1,s,5,False,j)` on the late part and `book.phase(m,k*a,1,s,n,False,j)` on the early part. Indeed the load of each early group is multiplied by k, while the outer root $1/k$ restores the original block count in the site exponents. These exponents add to those for n early pairs even for unequal group sizes. Apply this to the exact site products before upward rounding. The remaining signed term deletions, conditional absolute terms with old masks, low projection errors and the 481 masses are unchanged. This is implemented in `early_quotes.phase`.

**High resource terms.** Keep the 36 old inputs. In early blocks chosen by the middle plane, the high list has an intact intersection of size six or seven. If that size is u, use $c=n+u-7$ intact retained edges. Some group has at least $h=\lceil c/k\rceil$ of them. Combine h such pairs with the ten late cells. Use $c-h$ groups of two and $14-2c-e$ singletons with $e=1_{v_1\ge448}$, plus the old dense E1 bound when e is one. All retained edges have the required projections even on subsets. A zero singleton costs zero in these nonnegative inputs. The high residue estimate uses its own high list. Apply the original `charged_profiles.curves` with precisely these arguments, retaining the absolute conditional comparisons on mixed terms and the whole-draw signed comparisons only on their valid terms.

**No early test.** Use the two sides and high-center estimates of [sparsecost/pricing.md](../../sparsecost/pricing.md) with the general resource table and no sparsity assumption. For even powers two and four use the mean of the bounds on $X+2Y_i+O$ for the two middle channels i. Keep the full low pair X and the shared opening O. The five late blocks and four low L1 cells per side give `single_side.moments` as in [sparsecost/sources.md](../../sparsecost/sources.md) with the 44 independent T0 slots in B. The paired low error still uses two separate late blocks. Apply the same comparison to the carried high middle at even powers only. On an ordinary opening the fourth upper mean is
$$
 S_4+.004F_4^{3/4}+6\cdot157353S_2+4\cdot4300000F_1+3\cdot157353^2
$$
with the signed upper moments S and absolute bounds F of the cited calculation. On the two weak blocks and columns without an opening use $S_4$. After taking fourth roots add $\eta\kappa(R_{\rm other}+\sqrt{U_{\rm late}Z_{\rm late}})+11$ and the high carry $(5/4096)(16\sqrt[4]{M_4}+\sqrt[4]{L_4})$. Here $\eta=1.774$, $\kappa=7.212(5/258048)$ and the height is $6405/32+(2267/2150400)U$. Use event means in these expressions by Cauchy and Jensen, with the same initial-integral sorting as in [pairedlanes/pricing.md](../../pairedlanes/pricing.md). Price the other 50 inputs by `full.shape` plus 16 individual T1 cells, and the late ten by `t.new_cells`. This is `early_quotes.single`.

## Zero blocks and ordinary openings

Only the opening blocks 12 and 13, at columns 96–111, need the four-word comparison under A and B.

* For blocks 0–11 use [pointcost/projected_slots.md](../../pointcost/projected_slots.md), since every root row is active. For blocks 14 and **15** apply the block-14 proof of [fullcost/inputs.md](../../fullcost/inputs.md) at rows $(66,77)$, column 4, labels $(12,268)$ and at rows $(96,107)$, column 2, labels $(710,966)$. Both pairs have complete eleven-slot labels in the same columns and independent uniform images under B. The difference matrix, 176 digits per target column, 128 native words, codimension 49 and polynomial degree 12 are unchanged. The second pair is wholly before row 109. No activity of the first five E rows is required for the opening.
* Every block 16–22 either has a whole T1 half with a nonzero short multiplier or is identically zero. These blocks begin and end on half boundaries and use only rows below 65. A zero block contributes zero opening energy, so its centered deviation may be increased to zero before charging the positive excess. Blocks 23–29 have live halves from late rows through 108. Use [shifts/argument.md](../../shifts/argument.md) on the live halves. `verify_groups.py` verifies the two dense tests plus other openings fit the inherited allowance.
* For image activity, in each block 0–11 retain a low L1 cell, with zero mass at most $\tau(16^{-128}+2^{-390})$. In 12 and 13, if the corresponding rows of S1 vanish the block is structurally zero. Otherwise Boolean position and lane choices witness a nonzero E1 polynomial. The dense pairs supply witnesses in 14 and 15 by a nonzero T0 label, and the remaining live halves supply a nonzero cell except with mass $\tau16^{-128}$ each. Keep the $2^{-48}$ reserve for these tests, the gain exceptions, and the extra point witnesses at most $48/q^4$ before transfer. In 12, 13 and 16–22 structural zeros depend only on the early masks and fixed query. If a setup-independent coin for an earlier partial is required, include it in c throughout (2). This preserves the first-pass weight.

Exclude energies outside $[2050,7600]$ only on **live** image layers. This costs at most $2400\tau\Pr_{\rm grid}(E\notin[2050,7600])$, as in the spread proof. A structural zero contributes zero energy. For upper weights use the nonnegative marginal comparison, valid by monotonicity at zero. For the multiplier use zero centered deviation on structural zeros as in [repairclass/README.md](../../repairclass/README.md). For lower weights use the actual floor of the column average. The image blocks at column j are
$$
 \left\{\left\lfloor\frac{(j-240)\bmod512+512r}{80}\right\rfloor:
 0\le (j-240)\bmod512+512r<2400,\ r\ge0\right\}.
$$
At most two can be structural zeros, so that floor is at least 1025. With $n\ge5$, blocks 12 and 13 are active. Two other zero layers at one column would each require all their incident early T1 rows to vanish. In their union some list loses at least three edges, impossible. This gives floor 1537. All seven retained edges on every list guarantee live halves and floor 2050. `grouped.audit` verifies these incidences. The new tariff scans in `bound.knots` start at the stated floor and include $j<32$.

For the two weak blocks the four image layers are from blocks 4, 11, 17 and 23. Only layer 17 can be structurally zero. For t active layers take $X',Y'$ as the means over the live layers of the chosen cell and other seven, respectively. Then the physical means are $X=tX'/4$, $Y=tY'/4$. The same hinge bounds as [the spread argument](../spread/proof.md) equation (4) apply to $X',Y'$ by averaging t marginal inequalities. The set of layers is fixed at c. The upper cap tail uses $X\le X'$. On $Y'\ge3901$ and $X'-Y'\le d_k$ the integer $u=\lfloor Y\rfloor$ satisfies
$$
 u\ge\lfloor3901t/4\rfloor,\qquad \lfloor X\rfloor\le u+\lceil td_k/4\rceil.
$$
For t=3 the exact scan checks
$$
 (k-1)p_1(\min(14336,u+\lceil td_k/4\rceil))\le7(p_1(u-1)-1)
$$
for k from 2 through 7 with the original $d_k$. For k=8 the mass bound is already one. Thus the same spread surcharge applies. The rounded stand-alone surcharge is 7,526 ppb and the exception charge 376 ppb. They are added unrounded before the final ceiling. No division by the observed survival probability occurs.

## Tables on the real L0 law

Each construction below works for every ordinary query. Take the 1024 columns $1408\le c<2560$ with $(c-1408)\bmod9\ne8$, sorted, and put a unit in each in its own distinct root row i in sorted order. No other entries occur in these columns. This gives full tail rank. In the other 128 tail columns choose all coefficients in 997 rows freely in $\{-1,0,1\}$, leaving the 27 designated rows below zero there.

Before the tail make the following anchors, all in M row zero. For $0\le r<32$ with $r\bmod8<4$, choose distinct offsets u and columns c with $256r+u=6c+2$ and $c\bmod5<4$ as in `families.anchors`. Place $-64$ at c and $-X^a$ at $c+171$. The latter starts at $256(r+4)+u$. Use $128\le a\le1920$, for instance 128 on every pair. In row 32 of the response choose one more distinct u with $256\cdot32+u=6c$ and place $-1$ at c. All remaining positions before the tail are zero. To omit an early row remove its own anchor entry.

The ordinary base-128 words are legal. The only large digit is in one of the four lower planes, and even filling the other positions at magnitude one stays in the centered range. The mask embedding has stride 32 and the absolute coefficient sum of each L0 mask is 51. All L0 coefficients are bounded by $997\cdot51$ in the free tail columns, by two in the unit columns, and by 128 before the tail. These fit the real asymmetric pass interval. Recombination and the low six radix-eight digits therefore give the prescribed M and E with no conditioning. The tail starts exactly at response row 33. Before it, a retained pair gives a single nonzero slot on each row, since multiplication by 64 puts the mask wholly in digit two. The two values are related by multiplication by $X^a$ and are units. At each u the simultaneous windows are disjoint, and different u use independent setup entries.

In rows 33 through 59 choose one low slot $u=6c\bmod256$ with $\lfloor6c/256\rfloor=r$ from the unit columns above, avoiding all earlier chosen u and using $i>0$. The 27 labels i so selected are the 27 excluded rows in the free tail columns. On the square of these 27 rows and chosen addresses the one-mask rule of [fullrankearly/README.md](../../fullrankearly/README.md) applies. Each diagonal has its own fresh mask and all higher slots of that column vanish. The conditional first-failure count made before requiring passage is at most $54\cdot2^{-128}$ for the two signs together. Outside this event the square gives all 27 products while leaving the pre-tail anchor slots unchanged. This is exactly the gain needed for the joint window comparisons. It requires no joint rank among the earlier whole products.

| Omitted rows and change | Concrete failure of stronger tests | Test outside the tiny square loss | $D_*$ ceiling |
|---|---|---|---:|
| None | 16 dependent whole-product pairs | $G(7,1)$ | 7,922 |
| 0 through 15 and 17 through 19 | 19 zero rows and all of block 16 zero | $G(5,1)$ | 28,851 |
| 12 through 21, set $u_{25}=u_1$ and use the same shift | Block 17 zero and $E_5=E_{29}$ | $G(5,2)$ | 81,549 |

The third line has only five available edges in list 5. Keeping all five in one group would require the two identical windows to be independent. Splitting them between groups works. Each family contains at least $3^{997\cdot128\cdot2048}=3^{261357568}$ fixed admissible tables. The additional one ppb covers the square loss by (2). `families.py` checks the offsets, allowance, shifts, placements, covers and pivots. Conversely, deleting all pre-tail anchors in the first family still gives full tail rank and L0 pass probability one. Then rows 0 through 32 vanish for every mask. List 0 has at most two intact edges. Thus there is no universal small upper bound on the frequency of failing $G(5,2)$ even under A and B.

## Arithmetic and scope

[families.py](families.py) checks the examples. [grouped.py](grouped.py) uses [the grouped phases](early_quotes.py). [verify_groups.py](verify_groups.py) checks forward placement, the powers at the tariff endpoints, the sparse convolution for both opening blocks and all totals by reverse integration at finer precision. [The reverse log](verify_groups.log) lists the ceilings. [NativeWindows](../pool/modules/NativeWindows.lean) proves the finite projection and selection steps with their supplied hypotheses. The probability applications are written proofs.
