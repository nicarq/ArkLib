# Preserving the earlier products

## Family

Use the [ideal experiment](../overlap/argument.md#statement-and-scope). Fix an admitted root and any ordinary query before the setup or proposals are drawn. Work over $F=\mathbb F_q$ with $q=2^{32}-99$ and $R_n=F[X]/(X^n+1)$. Index from zero. The setup is one uniform $U\in R_{2048}^{2560}$ with repeated addresses identified. The [root decomposition](../reference/model.py) has five digits of radix 128. Write $M$ for its $1024\times2560$ digit matrix over $R_{2048}$.

There are two separate certificates. One controls the **masks** via a row set $A$. The other controls the **images** via a row set $D$. The sets can be disjoint. The [local alternative](copies.md) replaces the image condition below even when every row has a duplicate.

**Mask certificate.** Choose $180\le k=|A|\le1024$. Put $t=\max(3,\lceil k/128\rceil)$ and $b=\min(3,8-t)$. Use the interval $L$ of $128t$ columns starting at $1408+128b$. Its six slots per column occupy exactly $d=3t$ whole rows of the next witness, $R=[33+3b,33+3(b+t))$. Choose $k$ columns in $L$ and any bijection $i\mapsto c_i$ from $A$ to these columns. The column test in [the next section](#early-rows) must pass. One construction for every $k$ gives priority to columns with $16\le6c\bmod256\le250$, then orders by $6c\bmod256$ and finally by $c$. The [check](positions.log) covers all 845 sizes.

* For $i\in A$, use $M_{ij}=\epsilon_i X^{32v_i}B_j+1_{j=c_i}\delta_i$, with arbitrary signs and shifts. Call the changes at $c_i$ tags. Each $\delta_i$ has odd coefficient sum. The $B_j$ are common to these rows. Outside $L$ use the same polynomial $B_j=S$ supported on multiples of 32 and reducing to a nonzero monomial modulo three. Inside $L$ the $B_j$ can differ.
* For $i\notin A$, require one common polynomial per row outside $L$, supported on multiples of 32. Inside $L$ these rows have no mask condition.
* Require that all rows are nonzero and that the integer negacyclic coefficients of $M$ are between $-7$ and $7$. These are legal digits because $7\sum_{i=0}^4 128^i<q/2$. Individual entries can be zero. The tags may use all 2,048 coefficients.

**Image certificate.** For $k\le384$ take $D$ to be the [180-row set](positions.py) and otherwise the 256-row set. Bit $j$ of word $b$ indicates index $128b+j$. The smaller set is contained in the larger one. Require in each of the [two degree-1,024 factors](../retained/argument.md#scope)
$$
          \operatorname{rank}M-\operatorname{rank}M_{D^c}=|D|.
$$
Equivalently $(T_0[i])_{i\in D}$ are independent uniform conditional on all the other images, where $T_0=MU$. Indeed, the rank difference is the dimension of the image on the kernel of the other rows. Translate between fibers by a preimage of the desired difference, as in [independentChanges](FreeImage.lean). No other T0 images need be independent. Every column below 1,408 equals column 2,559. Any change on those earlier entries can be offset by subtracting the total change at 2,559. This preserves T0 and the unreduced ordinary L0 response product.

The [296-image comparison](../response/prices.md#the-spanning-class) now applies. All columns from 43 to 169 and all rows are active. The four [response anchors](../response/response.md#tests-on-the-root) belong to $D$ and their residues modulo 128 are at least 59. The compression indices used in that test have smaller residues. The anchors remain uniform given them. The [partial-opening tests](../shortspan/openings.md) and the [eleven usable L1 blocks](../shiftprice/earlier.md#from-raw-t0-images-to-16-consecutive-outputs) use only activity here.

## Two constructions

First, set all background entries to one and take $\delta_i=1$, with $D\subseteq A$. With $P=\sum_j U_j$, each row reads $P$, plus $U_{c_i}$ on $A$. The variables $P,(U_{c_i})_{i\in A}$ are independent uniform because column 2,559 is unassigned. The image certificate holds and the rank is $\min(k+1,1024)$. This gives examples at every rank from 181 to 1,024. The full-rank case includes [separate](../response/fixture.py). Even with $A=D$ of size 180, all 844 remaining rows can vary in the 204 unassigned columns of $L$ without spoiling independence, by compensating each assigned column at 2,559. The ranks of such variations can differ.

Second, take $k=180$ and $A\cap D=\varnothing$. Use one as background and one as tag on $A$. Of the 204 unassigned columns of $L$, choose a set $Y$ of 180. Add $I+\mathbf1\mathbf1^\top$ on $D\times Y$. All other rows retain entries one on $Y$. These columns, balanced at 2,559, reach every change on $D$ alone since $181\ne0$ in $F$. See [privateBlock](FreeImage.lean). Reserve one all-one row, and 24 further rows each with a single increment at a different remaining column. The matrix now has rank 385 in each factor by subtracting the all-one row. Its columns outside $L$ coincide, so the remaining 639 rows may vary freely in the other 204 columns of $L$ with no effect on rank or the two certificates. This leaves **130,356 polynomial entries** with only the coefficient constraint. [The reconstructed instance](separated.py) uses nonzero scalar polynomials there.

## Early rows

Use a single prospective draw at each earlier level and keep response passes when using their digit representations. As in the [earlier argument](../carry/argument.md#first-passing-draws-at-l0-l1-and-l2), apply the first-passing cost at the end. Fix all proposal coins except those being counted. Each L0 mask $C_i$ has 31 signed ones and ten signed twos on stride 32. The [unfiltered decoder](../independent/sources/akita-challenges/src/sampler/stream.rs#L205) gives 87 support bits and 41 independent signs, hence $2^{128}$ equally likely distinct masks.

Write $s_i$ for row $i$'s entry outside $L$. The common response $Z=\sum_i s_iC_i$ has stride 32. Each actual response coefficient has magnitude at most $51\cdot1024\cdot7<q/2$. On a pass use six balanced radix-eight digits per column. Unmodified early rows of $S_1$ are the three phases of the repeated six slots for $Z$, since advancing 256 slots advances four positions modulo six. They span dimension three in each factor except on mass at most $2^{-41}$. The [three-phase proof](../rotloss/rows.md#repeated-bands-and-two-row-types) uses just stride 32, digit shortness and nondivisibility of $Z$ by three. Here fixing all but one mask's signs for $i\in A$ leaves at most one sign assignment with $Z=0$ modulo three because its multiplier is a signed monomial modulo three. Every phase occurs outside $R$.

For output $a=0,1,2,3$, set
$$
 J_a=[16,256)\setminus[64a+14,64a+53).
$$
All six residues occur in $J_a$. For each $r\in R$ require at least $d+2$ assigned columns $c$ with $6c=256r+j$, $j\in J_a$, $j+5<256$. Also require eight such columns on $[16,128)$ for each of the first six rows of $R$.

Here is a rank test on one row $r$ and its first $d+2$ eligible positions. If the row lies in the span of the other $d-1$ modified rows and the three common templates, its restriction lies in the span of those other rows and the constant vector. The templates are constant on these positions since $j$ has fixed residue modulo six. Choose at most $d$ pivot coordinates deterministically for that latter span and take two nonpivots.

For a fixed candidate pair, freeze the other masks and enumerate the value
$$
 \epsilon_i X^{32v_i} C_i + \epsilon_{i'} X^{32v_{i'}} C_{i'} .
$$
It has at most $9^{64}$ possibilities. This fixes the two masks' combined contribution through **every** $B_j$, even inside $L$. All masks outside the pair are fixed. Both complete six-slot changes lie inside $r$, so the other rows and the pivot rule are fixed. When the pair is nonpivot the values at all pivots of row $r$ are fixed as well. Membership in the span forces both projected low slots. Each projection distinguishes the short coefficient pairs. After subtracting the known background including all other rows, the low slots give $\delta_iC_i$ and $\delta_{i'}C_{i'}$ modulo eight. Each $\delta$ is a unit because modulo two the ring is $\mathbb F_2[X]/(1+X)^{2048}$ and an odd sum suffices. Lift an inverse using $(1+2z)(1-2z+4z^2)=1$ modulo eight. Mask digits in $[-2,2]$ are then unique. See [liftUnit, twoMasks and masksShort](FreeImage.lean).

This counts at most one passing pair per sum. No uniformity conditional on the sum or the pass is used. Sum over the two factors, four $J_a$, rows and candidate pairs. Repeat on the first six rows on $[16,128)$ alone. The total additional mass is at most
$$
 2\left(4d\binom{d+2}2+6\binom82\right)9^{64}/2^{256}<2^{-37}.
$$
Consequently all $d+3$ independent early products can be adjusted on each $J_a$. The first six modified rows have rank six on $[16,128)$.

## Late rows

Put $J'_a=J_a\setminus[128,195)$. [Assembly](../moving/history.hpp#L120) gives openings up to slot 16,767, T0 digits from 16,768 to 28,031, then 67 suffix slots in row 109. On $J'_a$ every entry of rows 65 through 109 is an opening, a T0 slot or zero. In particular no unrevealed suffix value enters the minors below.

Choose a maximal independent set of early rows **on $J'_a$**, and matching pivot columns, in each big field factor. The pivot set $E$ has size at most $p=d+3$. When $a=3$ start in $[16,128)$, giving at least six pivots there. This choice depends only on L0 masks. We never assume the early rank on $J'_a$ equals its rank on $J_a$.

For each $65\le r\le109$ let $C_r$ consist of the columns of $J'_a$ reading a digit of an image in $D$ in that row. We need distinct choices in $C_r\setminus E$. The [pair test](positions.py) checks this for **every** admissible $E$.

* Each singleton has more than $p$ candidates, or more than $p-6$ for row 65 at $a=3$. In that case all its candidates are at least 195.
* For every $2\le s\le45$, fewer than $s$ rows have at least $s-1$ other rows with pair union of size less than $s+p$. A violating set of size $s$ after the deletion would have union of size less than $s+p$ before it. All $s$ rows would then fail the pair test.

[distinctPivots](FreeImage.lean) proves the resulting matching by Hall's theorem. The numerical thresholds use $p=12$ on the smaller set and $p=27$ on the larger. The latter covers $d=12,15,18,21,24$. Fix a matching before T0.

Enlarge the early minor one row and its matched column at a time. A chosen T0 slot has index $11i+u=256r+j-16768$. It reads eight native layers $8u+w$ of image $i$. Choose $w=0$ or 1 to avoid the top digit modulo eleven. This selects one plane of a group of 256 raw field words. The groups selected for different rows are disjoint since $j\ge16$ separates chosen slots across rows. Even when the other ten planes are held fixed there is no assumption that this last plane is uniform.

Hold all raw words outside this group fixed. Enumerate at most $8^{10\cdot256}$ choices for those ten planes. The remaining plane affects just the new diagonal entry by $X^{256w}$ times a degree-below-256 polynomial, injective in either field factor. On a first zero determinant the previous minor is invertible, so there is at most one possible remaining plane, hence at most one raw group per enumeration. See [oneBadDiagonal and oneRawLayer](FreeImage.lean). The denominator is $q^{256}$ from the **unconditioned** group. Summing over the first failed step costs at most
$$
  2\cdot4\cdot45(8^{10}/q)^{256}<2^{-503}.
$$

Thus on $J'_a$ we can adjust all 45 late products while preserving the early rows. First adjust early products on $J_a$, then fix late products on $J'_a$. Both adjustments exist over $R_{2048}$ by combining the two field solutions and are linear over that ring. The desired changes may use the now known suffix. The rank certificate itself did not expose it.

For the [middle and raw moments](../shiftprice/modes.md#groups-and-retained-masks), use only rows through 108 given T0 and the L0 coins. The initial 256 addresses are still free. The fourteen early rows follow step four, with either an independent modified product or a common template, used at most three times on each side. Runs of three use distinct products. Ten distinct late products remain uniform given the early products. The [spectrum grouping](../pairenergy/spectrum.md#uniform-images-in-small-groups) therefore permits four groups of five and one of four. No later observations are fixed in this comparison.
