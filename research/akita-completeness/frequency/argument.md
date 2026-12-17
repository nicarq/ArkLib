# Frequency of usable T2 images for each honest input

## Setting

Use the [direct fp32 profile](../refs/schedule-catalog.tsv#L94), one dense group and chunk, with the [corrected radices](../reference/model.py). Fix any admitted root and ordinary query independently of setup and coins. As in [the ideal model](../fullrank/review.md#why-the-setup-comparison-is-exact-here), a repeated setup address has just one value. Fresh ideal outputs at distinct labels are independent. Begin with one candidate at each early stage, retain only relevant constraints, and postpone the change to first-passing draws. Fix setup-independent early coins including a passing L0 candidate. All claims below average over the setup. The proof uses local observations of that tape for different blocks separately.

Let $q=2^{32}-99$, $F=\mathbb F_q$, $R_m=F[X]/(X^m+1)$. Each ring for $m=2048,128$ has two field factors of degree $m/2$ over $F$, corresponding to $X^{m/2}=\pm i$ for $i^2=-1$. Use the [short-entry property](../carry/argument.md#local-linear-observations). In either component a pair of sufficiently short coefficients is identifiable. A collision of $(a,b)\mapsto a+i b$ implies that the sum of the squares of the two differences is divisible by $q$.

For a T2 block $b$ between 23 and 28 let $y$ consist of the last half of $T_1[8b-124]$, seven whole images and the first half of $T_1[8b-116]$. These 16,384 raw words become $s$, a list of 1,024 polynomials in $R_{128}$, by [digit decomposition and packing](../law/prefix.hpp#L10). It recovers $y$. The ten T2 outputs are inner products of this same $s$ with ten disjoint rows of the setup. Row $a$ reads big entries $64a$ through $64a+63$, splitting each into sixteen consecutive small entries. Earlier T1 products act only on big entries 0 through 255. Call rows 4 through 9 high.

The guarantee is three outputs per block, in addition to the [previous nine whole blocks](../exterior/argument.md#which-images-are-covered). The choice can vary with the earlier observations. Within a block it is fixed before seeing the new image values. All three outputs are zero when the source is zero. Otherwise their joint law on the indicated good local fibers is uniform. We bound the actual joint probability of reaching L3 and failing the energy or price tests below.

## Observations and ranks

Let $M$ denote the matrix of root digits. Observe $z=T_0[I_b]$ where $I_b$ consists of all indices whose eleven slots intersect the nine S1 rows in this block, as in the [layout](../retained/argument.md#one-block-at-a-time). This fixes those rows. Write $L$ for the row space of these observations, viewed as functionals on the single uniform setup tape via the coefficient dot product. The dimensions of its two large components are $r_+,r_-$ over the corresponding extension fields. Write $r=r_++r_-$. Scalar dimension is $1024r$. Each component has the same rank as the corresponding multiplication system, up to the permutation of dual factors. Use the same dual convention everywhere. Let $c_\pm$ be the dimensions in $L$ supported on the first 256 big entries alone, and $c=c_++c_-$. These numbers precede $z$.

After observing $z$, add the nine **whole** T1 outputs as linear maps without yet fixing their values. Write $t_\pm$ for the two rank increments modulo $L$, and $t=t_++t_-$. For the seven interior outputs alone write $f_\pm$ and $f=f_++f_-$. All these multipliers are supported on the first 256 big entries, so the ranks are modulo just the spaces counted by $c_\pm$. Let $D$ be the scalar increment from observing the actual slices $y$ instead. Put $d=\lfloor D/1024\rfloor$. The law of $y$ given $z$ is uniform on an affine space of size $q^D$. There is no divisibility assumption on $D$.

After fixing the interior outputs one may vary just one large factor on the residual kernel. The projection of either factor onto either half of a big entry is injective, since its halves are scalar multiples of one another. Thus, with $u_\pm=t_\pm-f_\pm$,
$$
 0\le u_\pm\le 2,\qquad
 f+\max(u_+,u_-)\le d\le t,\qquad
 t_\pm\le d,\quad t\le d+2,\quad f\le 2d-t .
$$
The integer implications are [slicedRank](Frequency.lean). In particular $\delta=t-d$ is 0, 1 or 2 and each $t_\pm\ge\delta$.

## Counting low-rank observations

A live row has a nonzero fixed entry or touches a nonzero row of $M$. Use one of three classes determined before setup.

| $n$ | $p$ | Interior of the block |
|---:|---:|---|
| 9 | 2 | Some row has a fixed nonzero entry or receives at least two slots from one live T0 image. |
| 4 | 1 | There is a live row, but only single-slot contributions and no fixed nonzero entries. |
| 2 | 0 | No live row. |

Here $n$ bounds the number of rows of S1 needed, counting both endpoints. In the middle case each live interior piece of length one has its remaining ten slots in an adjacent row. This must be an endpoint since otherwise the first class applies. Only the first and last interior rows are possible. The [layout check](checks.log) also verifies this directly. For $p>0$ fix one qualifying interior row in advance. By the [ordinary row](../carry/argument.md#from-t0-to-t1-for-every-fixed-root) and [half row](../shifts/argument.md#the-boundary-row) arguments, any specified value of the interior outputs has probability at most $q^{-1024p}$ jointly with that row's local good event. The all-zero case uses $p=0$. We charge all earlier row exceptions once using [the previous union bound](../shifts/argument.md#probability-accounting).

For either sign write $j=t_\pm$ and $a=c_\pm$. Except on an event of small mass,
$$
  16r\le64+3\bigl(249j+(n-j)(a+j)\bigr).                     \tag{1}
$$

To see this, count possible patterns of the S1 rows when the increment is exactly $j$.

* Choose $j$ basis rows modulo the subspace of dimension $a$ in this factor. There are at most $2^9$ choices. Each whole row has at most $8^{2048\cdot249}$ patterns. Indeed a complete T0 image gives eleven base-eight slots but contains only $2048$ field words. With $v$ complete images and $l$ other variable slots the exponent in bits per 2,048 words is at most $32v+3l\le747$. For rows with 22 or more complete images use $11v+l\le256$. Otherwise the two partial images give at most 20 slots. Setup-independent entries are fixed. The check covers every actual row.
* Once the basis rows are given, the projected coordinates of each remaining row lie in a fixed space of dimension at most $a+j$ over that factor. Pivot entries determine them. A projected entry identifies its short preimage. A variable entry has at most $8^{2048}$ possibilities. The zero rows outside the class can be ignored.
* The pattern recovers all complete T0 images in the nine rows. At most two images are cut by the outside boundaries. Deleting these loses at most four component dimensions. Thus the probability of each specific pattern is at most $q^{-1024(r-4)_+}$. This bound uses the rank of the original linear T0 observations, with no assumption that they are independent.

If (1) fails, the integer gap saves at least 2,048 bits. The conversion from $2^{32}$ to $q$ costs a factor below two since $r\le422$. The basis choices across all $j$ cost at most $2^9$ per sign in total by summing the binomial counts. Summing over both signs and six blocks costs less than $2^{-2030}$. Summing (1) and using $t_\pm\ge\delta$ gives [addRanks](Frequency.lean),
$$
 32r\le128+3\bigl(249t+(n-\delta)(c+t)\bigr).                 \tag{2}
$$

## How many patterns can cause a loss of output rank?

After $z,y$ the target is a linear map on the remaining affine fiber. Failure of surjectivity implies that some nonzero output functional pulls back to the observation space. This uses [the linear row criterion](../retained/argument.md#row-test). Select a nonzero output row in that functional. Its pullback there applies the same functional to multiplication by each small entry of $s$. No other row acts at those addresses.

Suppose the possible pullbacks there are contained in a space $W$ of scalar dimension at most $1024k$ stable under the big negacyclic shift. For a fixed nonzero small output functional the list of possible $s$ has size at most
$$
                       16^{1024k}.                          \tag{3}
$$
The two cases have different proofs.

**Both small factors active.** The map from a small source entry to its pullback is invertible by the nondegenerate field pairings. Undo it and the invertible packing. A space of dimension at most $1024k$ on a grid of alphabet size 16 has at most the displayed number of elements, by choosing pivot coordinates.

**One small factor active.** The pullback is in the subspace $P$ of small coefficient pairs $(x,\sigma x)$, $\sigma^2=-1$, in the dual dot-product coordinates. Put $U=W\cap P$. A shift by 64 positions simultaneously in each big polynomial sends $U$ inside $W$ and makes it disjoint from $U$ except at zero. Indeed, along each stride-64 chain the original and shifted pair relations together force $x_{j+1}=\sigma x_j$ at every step, using the antiperiodic extension of the 32 chunks. Then $x_{j+32}=x_j$ and $x_{j+32}=-x_j$. See [separate and halfDimension](Frequency.lean). The space is stable because observing a whole big product gives every rotated functional, and restricting to whole rows and projecting onto whole big entries preserves that property. Thus $\dim U\le512k$.

Undo the nonzero field functional on that one factor. Each pivot of the transformed projection below encodes two logical digits, with at most 256 possible pairs. To check the packing, suppress the base index $k_0<16$. For $j=1,2,3$ set $a_j=x_{4k_0+j}$ and $b_j=x_{64+4k_0+4-j}$ for the logical digits. The projected coefficient is
$$
 p_j=a_j+b_j+\sigma(b_{4-j}-a_{4-j}),\qquad
 p_j+\sigma p_{4-j}=2(a_j+\sigma b_{4-j}).
$$
This change is invertible since $(I+\sigma J)(I-\sigma J)=2I$ for the reversal $J$. The singleton pair already has the required form. Each logical pair is identifiable by shortness. This gives $256^{512k}=16^{1024k}$ patterns, proving (3). The [packedPair](Frequency.lean) identity and [basis-vector checks](verify.py) cover both signs.

Each $s$ recovers $y$. Accounting for all nonzero multipliers gives an upper list size $(q^{128}+2q^{64})16^{1024k}$ per row. With mass per listed $y$ at most $q^{-1024e}$ and $k=8e-2$, the product is below $2^{-4095}$ for each $1\le e\le16$. The [integer test](verify.py) also checks that simply increasing $k$ by one makes this estimate at least one.

## Choose three rows before seeing the images

For any space of big functionals used below, retain the part supported on a set of output rows alone. Its dimension in units of 1,024 is an integer, since all its constraints concern whole big polynomials. Removing one row decreases this dimension by the dimension of the projection to that row in the same units. Repeatedly delete the first row with decrease greater than $k$. Each deletion spends at least $k+1$ units. This is [pruneRows](../shifts/Coverage.lean). Keep the lowest three survivors if available. Restricting again to these three can only reduce the possible projections. A bad joint functional on the triple violates the list test on at least one selected row.

Use the following two choices. The lists in the second choice are deliberately computed before reading $z$.

1. **All ten rows.** For $d>0$ use the space generated by $L$ and the nine whole T1 maps, which contains all actual observations. Its total dimension is $1024(r+t)$. Use $k=8d-2$. If $r+t<8(8d-1)$ at least three rows survive by [selectThree](Frequency.lean). For any fixed $z$ the list is fixed and $y$ has point mass at most $q^{-1024d}$. Apply (3) there. Enlarge the dual space only for counting the list. Conditioning on whole T1 images in place of the actual slices could change the mass calculation.
2. **Six high rows.** Project $L$ onto the high rows. Its dimension is at most $1024(r-c)$ since the prefix-only space is lost. The T1 maps disappear entirely. For each possible $e=1,\ldots,16$ use $k=8e-2$ and construct one fixed list from this space. If $r-c<4(8e-1)$ at least three rows survive. Use
$$
                  e=\max(1,d,p+t-d).
$$
This number may depend on the observation. We take a union over the sixteen fixed lists.

Here is the mass argument for the second choice. Fix a listed nonzero $y^*$ and consider histories with the indicated $e$. For $e=d$ use the conditional point mass directly. For $e=p+t-d$ use two steps. At fixed $z$ the probability of the specified endpoints given the specified interior, when possible, is $q^{-(D-1024f)}$. Since $d-f\ge t-d$, this is at most $q^{-1024(t-d)}$. The restriction to this value of $e$ is decided by $z$. Integrate the interior event on its local good observations to get the further factor $q^{-1024p}$. The local good test here is measurable from $z$ and the fixed coins. In particular it only uses the T0 observations of the selected interior row. This multiplication is the finite inequality [recoverExtra](Frequency.lean). It never asserts that the interior retains the same law after fixing $z$. Finally for $e=1$ a specified nonzero slice costs at most $q^{-1024}$ by the earlier half marginal, taking any one such slice in the listed vector. A source with $y=0$ gives zero outputs and requires no list test.

The [threeRows](Frequency.lean) lemma derives from (2) and the rank inequalities that
$$
 r+t<8(8\max(1,d)-1)
 \quad\text{or}\quad
 r-c<4(8\max(1,d,p+t-d)-1).
$$
For $d=0$ one has $t=0$ and (2) gives $r-c\le4$, so the high choice always works. For $d>0$ prefer the first choice when it applies and take the second otherwise. Outside (2) record a failed certificate and take any triple to define the statistic. The union of list exceptions costs less than $6(10+16\cdot6)2^{-4095}<2^{-4085}$. The first-choice lists need no union over all $z$ since the bound holds separately at every $z$.

On a good actual fiber fixing $z,y$, the map to the triple is onto or its source is zero. Translation in the kernel of the observations proves the uniform joint law in the onto case, as in [uniformGroup](../families/Uniform.lean). For a probability bound, integrate over the block's own fibers only. Drop restrictions from other blocks first. An intersection of their good events can change the conditional law.

## Probabilities after first-passing selection

The earlier local exceptions, nine ordinary blocks and added exceptions cost together at most
$$
 u=u_{\mathrm{rows}}+9\cdot2^{-19450}+2^{-2030}+2^{-4085}.
$$
Here $u_{\mathrm{rows}}$ is the unrounded [window sum](../shifts/risks.py). The [first-passing comparison](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2) costs at most $1.009$ for events of selected values through L2, jointly with reaching L3. It does not condition on reaching L3. The ideal setup word law here is exact. The resulting exceptional mass for availability of the local fibers is below $2^{-285}$. The following tests each use this comparison once.

### Energy

For an image $a$ write $A_a$ for the total energy in its eight packed digit cells. Define $E_*$ as the sum over the nine whole blocks and the three **smallest** $A_a$ in each block 23 through 28. The selected triple bounds the minimum from above pointwise. There is no claim of uniformity for an energy-minimizing triple.

For $N$ uniform images the comparison to independent balanced digits costs $(2^{32}/q)^{128N}$ by injectivity. Each 128-digit cell has 32 weights one and 96 weights two by the packing identity. Define
$$
 M_w(x)=\frac1{16}\sum_{j=-8}^{7}x^{w j^2}.
$$
The probability on the local good fibers of combined energy at least $B$ is bounded after integration by
$$
 (2^{32}/q)^{128N}x^{-B}M_1(x)^{256N}M_2(x)^{768N}.
$$
The nonnegative tilted indicator comparison is [tiltCover](Frequency.lean). A zero source gives no contribution. The [checks](verify.py) use upward rounding on a grid of step $2^{-4096}$ and independently clear all denominators.

| Images $N$ | Energy $B$ | $65536(x-1)$ | Upper bound |
|---:|---:|---:|---:|
| 10 | 445,000 | 295 | $2^{-196}$ |
| 3 | 149,000 | 533 | $2^{-200}$ |

Thus for $J$ denoting reaching L3,
$$
 \Pr[J\land E_*>4{,}899{,}000]\le
 1.009(u+9\cdot2^{-196}+6\cdot2^{-200})<2^{-192}.
$$
The sum of the caps is [energy](Frequency.lean). The same bound holds using the designated triples, before minimizing. This statistic alone cannot cap the maximum column energy.

### Image price tests

The [two plans](../retained/argument.md#charging-low-and-image-deviations-separately) need the cutoff 7,616 per cell and a bound on the sum of the clipped quadratic penalties per block. Take the nine whole blocks and one designated triple per later block. There are 864 selected cells. Check the common cutoff once, and the [plan-specific block allowances](../retained/bounds.tsv) for both plans. As in the earlier proof, unwanted terms can be omitted because each single-cell upper exponential moment used for the entire product is at least one. The choice can depend on $z$, since the product bound for a block is uniform over triples fixed before the output draws. For $p_0$ the exact tail above 7,616 under independent balanced digits, this gives
$$
 \Pr[J\land\text{any of these image tests fails}]
 \le 1.009\left(u+\frac{q}{q-99\cdot1280}
        (864p_0+30\cdot2^{-34})\right)<10001/10^{12}.
$$
The result concerns the 108 designated images. Using the cheapest three by energy for these different penalty tests would require checking the realized penalties as well.

For the [previous mixed and full scores](../shifts/argument.md#probability-accounting) one may now use these 108 images, optionally omitting whole offers. A block with a stronger earlier eligibility proof can use that proof instead, choosing the rule before any draws. Reuse the same allowances for all proposed positions and set omitted deviations to zero. Adding only the two new rank exceptions to the earlier calculation still gives
$$
 \Pr[J\land\text{exhaust L3 coefficient attempts}]
 \le \Pr[J\land V_{\rm mixed}>1{,}080{,}000{,}000
              \land V_{\rm full}>150{,}000{,}000]+8.96324\cdot10^{-7}.
$$
The price-test exception is already covered in this calculation. The energy tail is a separate result. The remaining probability depends on the other 192 images, response cells and partial-opening charges. It remains unbounded at the requested precision. Likewise, [the six moment conditions](../families/argument.md#what-would-suffice-across-all-earlier-folds) over the entire reached law and the L4 law after L3 selection remain open.
