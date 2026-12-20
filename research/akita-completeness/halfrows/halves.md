# One extra image in each response block

Use the [one-proposal experiment and packing](../foldlaw/argument.md#experiment). The root and ordinary query are fixed independently of ideal setup and fresh labels. For each block $0,1,2,3,4,5,10,11$, retain the earlier joint result on its original rows. Choose one additional row by the root alone. On the passing set outside the new exception, the first 64 logical coefficients of its output have the uniform law on the local fiber when the source is nonzero. The last 64 have the same marginal law. A zero source gives zero. The two halves can depend on each other and on all previous outputs.

## A smaller list

Let $z$ be the observations of the native groups of $T_0$ in this window and $L$ their dual span of dimension $D$. These observations and the masks fix the source $s$ of 1,024 packed entries. For row $a$ write $Z_a$ for functionals supported on its 64 big setup entries. Use the [prescribed-row method](../columnlaw/respcol/respcol.md#2-certificate-for-a-prescribed-row). Among the $k$ remaining rows, $k=7$ in blocks 0 and 3 and $k=8$ elsewhere, take the first minimizer of $\dim(L\cap Z_a)$. These intersections have direct sum in $L$ because their supports are disjoint. The dimension on the chosen row is at most $v=\lfloor D/k\rfloor$. See [rowDimensions and selectRow](HalfRows.lean).

If either half fails to be onto on the observation kernel, a nonzero functional supported in it pulls back to $L\cap Z_a$. A single-factor functional has paired coordinates $(x,\pm i x)$, with $i^2=-1$. It cannot vanish on a whole half unless zero. This is the [half-output test](../partialrank/products.md#four-final-outputs). Thus the multiplier is invertible on both factors. Invert it and undo packing. For a nonzero source both possible failures are covered by the **same** bilinear list, allowing every inverse multiplier of dimension 128. By the [bilinear count](../foldlaw/argument.md#counting-a-bilinear-image-on-a-grid) there are at most
$$
 \binom{v+126}{127}16^{v+127}
$$
patterns for $v>0$, with none at $v=0$. Use the archive's slightly larger bit allowance $\ell(v)=4(v+127)+4+\operatorname{bitlength}\binom{v+126}{127}$ and $\ell(0)=0$. The old additional $64t$ coordinates for the shift are unnecessary here. The list is fixed before setup and masks.

## Entropy available to pay for the list

Use the [repeated-mask lemma](../foldlaw/argument.md#repeated-draws-bound-one-proposal). It bounds the one-proposal probability of hitting the nonzero list and passing locally by $m\alpha+2^{\ell-H/m}$ for $m$ mask columns including the optional offset, given a bound $2^{-H}$ on the mass of any recovered input pattern. Here $\alpha=2^{-98}$ for blocks 0 and 3 and $2^{-129}$ otherwise. The local passing condition is retained in the hit event. No mask distribution after passing is assumed.

Write $h$ for the maximum number of readable slots contributed by any active $T_0$ piece. At $h=0$ use [the column complement](../foldlaw/argument.md#when-no-contributing-image-reaches-a-readable-slot). In blocks 0 and 3 the observations are empty. Elsewhere at most four nonzero rows are touched, all at the unreadable edge. A common nonzero short column starts both bases. At most seven columns complete their union. Omit any rows touching them, leaving at least three possible rows, including at least one outside the original two. This requires no exception.

For $h>0$ put $B=\ell(v)+130$, $g(n)=\lceil 8n/11\rceil$ and $C(h)=256(24h-g(h))$. A possible piece with $n$ touched and $e\le h$ readable slots costs at most
$$
 L(n,e)=256\min(32g(n),3(11g(n)-8e)).
$$
Let $L_0$ sum all possible costs, and $m$ count all possible rows reading an active slot. The one-image and all-row tests are $2B\le C(h)-1$ and $mB\le32D-L_0-1$. These use the [existing marginal and joint counts](../foldlaw/argument.md#finding-enough-input-entropy).

When $h=10$ or 11 test **both** choices $r=8,9$ as possible thresholds. Call the pieces with $e\ge r$ rich. Let $S_r$ be the sum of all potential rich losses minus the loss of one piece attaining $h$. Use a threshold if
$$
 3B\le 2C(r)-1,\qquad mB\le32D-L_0+S_r-1.
$$

* Two rich rows of the root independent in both big factors give two uniform products. Recover the one or two mask rows they touch with an offset. This uses at most three columns. Keep $r$ slots from the readable end of each piece.
* Otherwise the active rich rows share a common projective factor by [commonFactor](../foldlaw/Response.lean). Pay the full completion loss of an anchor attaining $h$. Its observation contains all eight groups. Fixing that product determines one factor of each other rich product by the known ratios. Its readable end contains at least $\lfloor8r/11\rfloor\ge4$ complete consecutive native groups, hence an entire first or last half. One factor and that half determine the full product. All other rich completion losses can therefore be removed. Absent pieces cost zero, so subtracting the potential saving is safe. The anchor loss is 6,144 at height ten and zero at eleven.

[The check](ranks.py) reconstructs each block from its slot indices. For the two distinct layouts it tests every integer $D$ from zero to the maximum allowed at each positive height. [Results](ranks.log) give minimum slack of 16 and 66 bits respectively. Dropping the $r=9$ option leaves 4,900 and 12,708 unresolved height and dimension pairs. Restoring the shifted list leaves 83,359 and 79,439. These counts include potentially unattainable dimensions.

Since $m\le44$, the additional one-proposal rank loss for all eight blocks is at most
$$
 88\cdot 2^{-98}+264\cdot 2^{-129}+8\cdot 2^{-130}.
$$
On the good local observations, [freeOnKernel and halfUniform](HalfRows.lean) turn the dual criterion into the marginal law by translation. The [price calculation](README.md#the-price-of-140-images) integrates each half separately.
