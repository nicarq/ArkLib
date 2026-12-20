# All ten individual outputs of block 29 at the four-shift root

Use the exact fixed root and zero query of [openings.md](../middlecost/openings.md), with signs $\sigma_i=1$ when $(i^3+i)\bmod1031<516$ and $-1$ otherwise, 60 positions $43r+1$ and their four-shift polynomials $V_r$. Keep the corrected one-group 73,231-byte schedule, the single uniform setup tape and the one-proposal law of [the block 15 argument](../fifteen/argument.md). Here and below all address intervals are inclusive. Put $q=2^{32}-99$, $F=\mathbb F_q$, $R_n=F[X]/(X^n+1)$, and write $U_j\in R_{2048}$ for the setup entries. Distinguish the uniform common T0 image $x$ from the indeterminate $X$. The results below assume [the ordinary-product repair](repair.md#preserving-the-ordinary-products).

**Result.** There is a common union of raw exceptions on the passing L0 branch of mass below $2^{-127}$. On the good local leaves, each of the ten physical T2 outputs in block 29 is uniform in $R_{128}$. In particular any specified 12 words have the independent uniform law. Use this as a marginal comparison for each output. No joint independence of the ten outputs or of different blocks is required. Selection through L1 costs the usual factor $251/250$ on nonnegative integrands and still leaves the selected exceptional mass below $2^{-127}$. This is a comparison jointly with reaching the prefix. Conditioning further on selection need not preserve uniformity.

## Before the last two products

Use the ordinary-product repair lemma for this root, checked separately in [taps.py](taps.py) and [repair.py](repair.py). Given $x$, the ordinary A0 relation and the eight B0 and one D0 ordinary products, the 640 entries $U_0,\ldots,U_{639}$ are still independent uniform. The repair uses only higher entries. In particular none of those observations costs a scalar on variations of this prefix. Retain the four ordinary F0 and H0 chain products in order, as in [the first two folds](../moving/history.hpp#L74) and [the block 15 argument](../fifteen/argument.md). They use only $U_0,\ldots,U_{31}$ and at most $2(255+127)=764$ scalar functionals. This fixes the whole S1 matrix and, at fixed independent points, E1. Uniformity on the resulting affine fibers follows because the coefficients at each step are fixed by previous observations.

Write $Z$ for the common signed L0 mask sum on length 64. Restrict to a passing proposal with $Z\ne0$ and $\|Z\|_\infty\le1024$. The first exception costs $2^{-128}$ by the one-mask argument of [the block 15 argument](../fifteen/argument.md). Conditional on supports, each coordinate has at most 1,024 independent signed contributions bounded by two. The second exception costs at most $128\exp(-128)<2^{-175}$ by the signed-sum bound and a union over 64 sites. The four-shift construction gives signed permutations on disjoint lanes. All balanced radix-eight digits past plane three vanish, since four planes represent every integer in $[-2340,1755]$. Each early S1 row $r<60$ is supported on $[6+2r,9+2r]$. Its first nonzero plane index is common to all rows by divisibility by eight, as in [the example](../middlecost/openings.md). These first entries are short units in both big CRT fields.

We need two rank tests on rows 60 through 108. In either big CRT field the following square minors have full rank outside the exceptions below.

| Rows | Setup columns | Rank |
|---|---|---:|
| 60–107 | $C=[195,211]\cup[224,254]$ | 48 |
| 60–108 except 100 and 106 | $C'=[130,175]\cup\{186\}$ | 47 |

The first minor uses no column of the nonlinear suffix of S1 row 109. That whole row vanishes on $C$. Also rows 97 and 108 coincide on $C$. They use the same slot in two T0 images 256 indices apart and their signs agree there. Globally put $D=S_1[108]-S_1[97]$, reserving D1 for the opening product.

To certify the minors, split $x$ into eight native groups of 256 words. Partition each centered word into intervals on which both signs have all digits above plane zero fixed. On every product of pieces the eight native group variables $P_b$, each a polynomial of degree below 256, enter affinely. The two signs have opposite slopes. Each $P_b$ injects into either large field. For a slot with $256r+j-16768=11i+u$, the variable part is
$$
 \sigma_i X^{256(11b\bmod8)}P_b
 \quad\text{if }u=\lfloor11b/8\rfloor,\qquad 0\text{ otherwise}.
$$
Rows 60–64 have constant E0 entries. At $k=256(r-60)+j$, the entry is $2\sigma_i X^{256t}$ if $8k+t=11i+2,\ 0\le t<8$, zero if absent. The leading homogeneous determinant has degree 43 or 42. Evaluate its formal variables at $P_b=X^{-256(11b\bmod8)}$ in the chosen field. This leaves only the signed incidences and the E0 monomials. With $W=X^{256}$, multiplication takes place in the degree-four subfield $W^4=\pm\sqrt{-1}$. The expanded ranks are 192 and 188 for each sign in [the first replay](witness.py), so each leading determinant is nonzero. This evaluation certifies a polynomial identity test, without requiring the evaluation point to be an attainable native group.

For a single word there are at most $2(\lceil q/8\rceil+2)$ pieces. Let
$$
 \eta=\max_{0\le d\le3}2\cdot8^d(\lceil q/8^{d+1}\rceil+2)/q .
$$
For a nonzero polynomial of total degree $d_*$ in eight group variables the raw vanishing mass is at most $8d_*\eta^{256}$. Indeed, on each product of pieces use the usual polynomial zero count $d_*$ times the reciprocal of the smallest group size and bound that reciprocal by the sum of the eight reciprocals. Summing each term over pieces uses at most $(q\eta)^{256}$ possible pieces in the omitted group and total size $q^{256}$ per other group. This argument counts $x$ before the ordinary observations are fixed.

## Two short windows for the last rows

Use the following two choices of agreement and disagreement windows. Every window has eight columns starting at an even index.

| Choice | $D$ vanishes | Signs in rows 108 and 97 are opposite |
|---|---|---|
| Left | 32–39 | 54–61 |
| Right | 76–83 | 88–95 |

On any one window choose a nonzero vector in the kernel of the early rows, separately in each big field and using only the L0 coins. This exists because at most six early rows meet a window even with all six possible planes. Test row 109 on the agreement window and $D$ on the other window. All four tests in both fields are nonzero outside mass $8\eta^{256}$.

Indeed, choose a nonzero vector coordinate $j$. On the relevant T0 slot $u$ there is some group $b$ and plane $0\le d\le3$ with $\lfloor(11b+d)/8\rfloor=u$. No other column of this window has the same slot residue. For each word in group $b$, fix its residue modulo $8^d$ and the digits above $d$ for both signs. There are at most $2\cdot8^d(\lceil q/8^{d+1}\rceil+2)$ pieces. Moving one step of $8^d$ changes only digit $d$, with opposite slopes. Consequently the tested scalar is affine in the injected degree-below-256 polynomial of step coordinates with nonzero slope, a monomial times the selected vector coefficient times $\pm1$ or $\pm2$. At most one group value on each piece can vanish.

In a dependence of rows 60–109 modulo all early rows, first restrict to $C$. Only $D$ and row 109 can remain among the late rows. The two window tests then eliminate row 109 and $D$, in that order. This works on columns above 31, hence also modulo the F0 and H0 chain observations. Therefore, on each good prefix with S1 fixed, the last fifty T1 products are jointly uniform independently of all the earlier T1 values. This uses both CRT ranks and the affine uniform law. No full-rank assumption about the first sixty rows after the binary observations is made. The early rows 16–23 and 43–50 are jointly uniform by their upper triangular pivots above 31. Together with the late rows these particular early rows are jointly uniform.

## Counting lists at two widths

Use the coefficient dot product on the setup. Let $T$ be the span of whole T1 observation functionals, on any specified union of big entries. Requiring vanishing on some whole compensator entries and projecting onto other whole entries preserves invariance under a common big negacyclic shift. Let the resulting space $W_0$ have scalar dimension at most $1024m$. If we also allow $k$ scalar observations before imposing the vanishing and projection, the space $W$ grows by at most $k$ modulo $W_0$, by rank-nullity.

For a fixed nonzero output functional in $R_n$, $n=128$ or 256, a list of multiplier digit strings whose pullbacks lie in a translate of $W$ has size at most
$$
 \begin{cases}
  16^{1024m+k}&\text{both CRT factors active},\\
  256^{512m+k}&\text{one CRT factor active}.
 \end{cases}
$$
In the first case the multiplication pairing and digit packing are invertible, so choose scalar pivots in the logical digit coordinates. In the second case the pullback lies in the paired subspace $P$ with each pair of length $n/2$ related by a scalar $\sigma$ satisfying $\sigma^2=-1$. A simultaneous shift by $n/2$ sends $W_0\cap P$ into $W_0$ disjointly from itself. The two pair relations would propagate by $\sigma$ around all 32 or 16 chunks, contradicting antiperiodicity for a nonzero vector. Thus $\dim(W\cap P)\le512m+k$. After undoing the field functional in native width 256 the pivot alphabet consists of $a+\sigma b$ for two digits, which identifies them by $2\cdot15^2<q$. At width 128 undo the invertible field functional and use the packedPair identity of [the packing identity](../frequency/Frequency.lean), as in [the frequency comparison](../frequency/argument.md). After one invertible linear change the same two-digit alphabet applies. Intersecting with an affine translate changes only the offset. A list determines the corresponding raw words by injectivity of digit decomposition.

## Averaging all four B1 reductions

Before fixing the remaining T1 values, consider varying just $U_{130},\ldots,U_{191}$ with all T1 products fixed. Only rows 60–109 can act there, so $m\le100$. All earlier chain observations vanish there. For fixed T1, the four reduced B1 products act linearly on this kernel. Except on raw probability below $2^{-65534}$, they are jointly onto $R_{256}^4$.

To prove this, take any nonzero tuple of their four dual multipliers. For a nonzero selected component $s$ the 62 big entries read 62 entire groups of 256 native words. Indeed slice $s$ starts at $b_s=0,27,55,82$, and at big entry $j$ its eight taps are the digit planes of group $j\bmod8$ in T1 row $b_s+\lfloor j/8\rfloor$. Here the four row ranges are 16–23, 43–50, 71–78 and 98–105. Their joint law was proved above. Condition only on the fixed prefix and the other three ranges for this list count. The selected groups remain independent uniform. If the tuple annihilates the kernel its selected pullback belongs to a translate of the restricted T1 space, the translation being the other three terms. For either activation type the count above is at most $16^{102400}$. A union over fewer than $q^{1024}$ nonzero tuples costs
$$
 q^{1024}\,16^{102400}/q^{62\cdot256}<2^{-65534}.
$$

This test itself uses only the four ranges and the fixed prefix. It is decided without the final two T1 products. Once it passes, conditional on every full T1 value and the prefix, the four reductions are jointly uniform. Consequently one can fix them without changing the conditional law of
$$
 Y=(\text{second half of T1[108]},\ \text{T1[109]})\in F^{3072}
$$
given all other T1 words and the prefix. In particular each possible $Y$ has mass $q^{-3072}$. This step handles the interleaving of all four reduced slices in the first F1 input. No independence of a reduction from the whole setup is claimed.

## Final pullback

Work on raw proposals before selection. When a later check fails, block 29 still has its prescribed T1 and ordinary and binary suffix data, independently of the earlier response planes that may have failed. Drop irrelevant stops on nonnegative integrands. For the actual leaf fix all T1 products and retain the A1 relation, B1 and D1 ordinary products, then the two F1 and H1 chain steps in order. These, together with S1 and the points and masks already fixed, determine all of S2 block 29. The ordinary observations cost at most $2047+5\cdot511=4602$ scalar functionals. The A1 relation reduces to zero, so its 2,047 possible high coefficients suffice. Its linear part depends on S1 and the masks. The D1 multiplier depends on E1. The B1 multipliers depend on $Y$ only on $U_{212},\ldots,U_{223}$, because the first four groups of T1[108] are already fixed. Retaining reduced B1 earlier adds no cost here because each reduction is a linear combination of the corresponding full product coefficients.

For physical row $a$ project the failing pullback onto
$$
 J_a=[64a,64a+11].
$$
The multiplier there is exactly the eight-plane packed digitization of $Y$, by the placement at small slot 15,808 in [the first two folds](../moving/history.hpp). Compensation entries in the table lie outside the entire output band $[64a,64a+63]$. Both the projected and compensation entries avoid $212,\ldots,223$. The output pullback must vanish on the compensation entries. Let $m$ bound the sum of the two big CRT dimensions of the projected T1 space after this vanishing condition. Let $k$ be the extra scalar cost and $g$ the number of field elements guessed to specify the additional observation spaces.

| $a$ | Compensation entries | $m$ | $k$ | $g$ |
|---:|---|---:|---:|---:|
| 0 | $C$ and both right windows | 6 | 6,130 | 512 |
| 1 | $C$ and both left windows | 14 | 4,602 | 0 |
| 2 | $C$ | 4 | 4,602 | 0 |
| 3 | $C'$ | 6 | 4,602 | 0 |
| 4–9 | None | 0 | 0 | 0 |

For the first two rows the compensators force all late coefficients to vanish by the preceding argument. Among the early rows only 0–2 or 28–34 can meet $J_a$, respectively. For row 2 the first minor leaves at most two late dimensions per factor, and for row 3 the second minor leaves at most three. Neither projection meets an early row. All observations vanish on the projections for rows 4–9.

For rows above zero, both levels of binary chains vanish on the chosen entries. For row zero pay an additional $2\cdot764$ for their complete observation dimensions. The F0 and H0 coefficients were fixed by the prefix. The first F1 coefficients were fixed by the four uniform reductions. Guess the reduced D1 product and the two reduced outputs of the first F1 and H1 products, using $256+128+128=512$ field words. This fixes every remaining chain coefficient for the list test. Each guessed observation space is now fixed while $Y$ varies. In particular the argument never treats a realized adaptive space as fixed without counting or averaging its possible values.

For a failure of surjectivity to a single $R_{128}$ output, some nonzero dual multiplier has pullback in the observation space by the linear row criterion of [the row test](../retained/argument.md#row-test). Restrict to the indicated entries, impose the vanishing on compensators and project. Apply the two list bounds to $Y$ before imposing the rest of the leaf observations. For each physical row the probability of such a failure on the good prefix is bounded by
$$
 q^{g-3072}\left(q^{128}16^{1024m+k}+2q^{64}256^{512m+k}\right).
$$
The four adaptive reductions already averaged here are the B1 products. For $a=1$ the two summands have at least 18,455 and 2,094 bits of saving respectively. The total over all ten rows is below $2^{-2093}$.

For each row separately, on the resulting good full affine leaves the output map is onto and thus uniform by translation on its kernel. The bad-rank tests are measurable from the retained observations. If other local good events are imposed, first remove their indicators from the nonnegative integrand before using this uniformity. The raw union bound is
$$
 e=2^{-128}+2^{-175}
   +\bigl(2\cdot8(43+42)+8\bigr)\eta^{256}
   +2^{-65534}+2^{-2093}.
$$
The checks give $(251/250)e<2^{-127}$. In particular the ten rows together require less than one ppb in exceptional probability. A bounded loss on an exceptional leaf must still be multiplied by its own cap. These comparisons apply to this root and query. The [cost calculation](README.md) uses them after dropping other restrictions.

## Checks

Run the following from this directory with Python 3.10 or later.

~~~sh
nice -n 16 python3 -B witness.py | diff -u witness.log -
nice -n 16 python3 -B replay.py | diff -u replay.log -
~~~

The first program checks the two field factors separately and evaluates the integer probability comparisons. The replay reconstructs slots in forward order, checks both determinants over the full eight-dimensional algebra $W^8+1=0$, verifies a deliberately singular row substitution, and checks digit carries, coefficient addresses and the mass estimate independently. These checks concern the stated finite subclaims. The affine conditioning and projection arguments are written proofs.
