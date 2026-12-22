# Projecting the late products with one rank condition

Use the [fixed honest request and ideal shared tape](../../historymass/README.md#experiment) with the original 73,231-byte schedule. In this note **A** is condition 1 of [the full response estimate](../../fullcost/inputs.md). In each degree-1,024 field the rank of the 1,024 by 2,560 root matrix $M$ is preserved on columns $[1408,2560)$. The two rank deficits from 1,024 sum to at most 47. We remove condition 2 there for the observations below. We make no assumption of full independence among early rows.

Use $R=\mathbb F_q[X]/(X^{2048}+1)$ with $q=2^{32}-99$. Write $U$ for the setup, $T_0=MU$, and $S_r$ for row r of $S_1$, a vector in $R^{256}$. Write $T_1[r]=S_r U_{[0,256)}$. Fix an L0 mask tuple on a prospective L0 pass. Rows 0 through 59 are its six-slot response and 60 through 64 belong to E0. These rows are fixed before setup. Rows 66 through 108 lie wholly inside the T0 digits. The additional parts of rows 65 and 109 are treated separately below.

## A simultaneous projection

Choose up to 14 distinct rows from 0 through 64 and one native 128-coefficient half of each product. Choose also any rows in 66 through 108 with **distinct residues modulo eleven**, one native half per row. The offsets can be different. Outside one raw setup event of mass below $2^{-6300}$, given $T_0$ the late windows are independent uniform jointly with *any attainable value* of the early windows. In particular the joint projection is onto if the chosen early projection is onto. This holds for every such choice simultaneously, as a statement about the affine maps on the conditional fibers. Different choices need not give independent observations.

Indeed, by A the first 256 entries of U are free given $T_0$. The tail can solve for arbitrary changes there separately in both fields. Uniform measure on the affine fiber projects to uniform measure. Once $T_0$ is fixed the chosen rows are fixed. If the late map fails to be onto on the kernel of the early map, a nonzero linear functional of the late outputs vanishes on this kernel and hence factors through the early outputs. Extend that functional from the attainable early subspace to the ambient space. By the constant-term pairing this gives
$$
 \sum_r A_r S_r + \sum_j B_j S_j=0 \qquad\text{in }R^{256}. \tag{1}
$$
The first sum uses k late rows with nonzero coefficients, the second at most 14 early rows. Each dual coefficient is a monomial times a polynomial of degree below 128. For example coefficient a of a product is extracted by multiplying by $X^{-a}$ before reading the constant term. Each nonzero multiplier is a unit since both field factors have degree 1,024. Each slot of an S row has a coefficient alphabet of size at most eight. Only the late rows will be counted as short vectors.

In the higher-rank field the deficit is at most 23. Fix the entire opposite component of U. Exposing an image that increases the span of previously exposed M rows in the higher-rank field gives a fresh uniform field value. The paired coordinates in [the CRT identification](../../retained/argument.md#scope) then give independent uniform raw words at any indices distinct modulo 1,024. Indeed with one of $a+i b,a-i b$ fixed, either a or b is bijective in the other component. In any fixed order at most 23 labels fail to increase rank, even counting labels exposed before the test begins.

A T0 image with label i occupies the eleven slots starting at $16768+11i$ in the flattened S array. A slot u of this image uses eight consecutive 256-word planes starting at $8u$. Dividing each plane index by eleven gives the word group and the digit within each word. At most three consecutive slots use at most four consecutive groups. All their raw indices are distinct modulo 1,024 after identifying repetitions of a word. Enlarge each distinct raw word to the full centered 32-bit grid at factor $2^{32}/q$. Its ten lower digits are independent uniform on $[-4,3]$. Among $8n$ planes in n consecutive slots at least $7n$ are lower planes, $1\le n\le3$.

### One late row

Choose a basis of M in the higher-rank field. At least $256-11\cdot23=3$ slots of this row lie on basis labels. Select three, taking a consecutive run from each label used. This is possible since the intersection of a label with the row is an interval. Their lower planes give at least $3\cdot7\cdot256$ independent digits on the enlarged grid. Take the marginal on these words only.

For fixed $A_r\ne0$, (1) places $S_r$ in a fixed scalar subspace of dimension at most $14\cdot128$ by multiplying the span of the early contributions by $A_r^{-1}$. Pivot coordinates determine a vector in that subspace, giving at most $8^{14\cdot128}$ possible short vectors. Union over $q^{128}$ choices of $A_r$. For fixed supports and offsets the cost before grid density is at most
$$
 2^{32\cdot128+3\cdot14\cdot128-3\cdot3\cdot7\cdot256}=2^{-6656}.
$$
This avoids paying for arbitrary field coefficients on the early side.

### Two or more late rows

Fix all multipliers. First expose labels cut by the ends of the chosen late rows, including the labels cut between two chosen rows. Each late row still contains at least 22 complete labels. Order these labels across the k rows by the starting column of their first slot. Starts are distinct, since in row r they are $16768-256r$ modulo eleven, and 256 is invertible modulo eleven.

At each start the other terms in (1) at that column are known. Their labels were cut or started earlier. The nonzero $A_r$ therefore predicts the entire first slot. Reveal the label's whole image. If it increases rank, the predicted slot specifies eight lower planes of 256 words, costing $2^{-6144}(2^{32}/q)^{256}$ conditionally on the past. Otherwise pay one. Predictions need only use the past on paths that have survived. [RareRead.predictable and sequence](../pool/modules/RareRead.lean) check the multiplication of these finite conditional bounds under the stated atom and past-measurability hypotheses.

At least $22k-23$ increases are tested. Union over the multipliers costs at most $2^{4096(k+14)}$. Before grid density this leaves at least
$$
 (22k-23)6144-4096(k+14)\ \ge\ 63488
$$
bits. There are at most eleven late rows and at most 23 complete labels per row. The common density budget $(2^{32}/q)^{256\cdot256}<2$ covers both calculations. Finally allow $2^{43+65}$ support choices and $16^{43+14}$ choices of offsets. This proves the advertised exception. The event depends on the fixed early tuple and $T_0$, so we can still average the projections given $T_0$ off that event. [NativeWindows.combine and projection](../pool/modules/NativeWindows.lean) check the finite onto and uniform averaging steps under the two map hypotheses.

## Where the projection is used

For each physical column j use $v_d=171(j-d)\bmod512$ and channels $w=v_d,v_d+512$, for $d=0,1,2$. In block b the T1 address is $1024b+w-15808=128r+t$. The window starts at native half $2\lfloor t/16\rfloor+(t\bmod2)$. [The placement check](observations.py) verifies the following on all columns.

* For each plane the ten cells from blocks 24–28 have ten different late residues. Use the full set for the high resources and any needed subset for the carried moments.
* Some two of these five blocks have eight distinct late residues across the low and middle planes. Hence each low side can use two uniform windows with the six other observations in those blocks fixed. For the high plane use any two blocks with four windows. These are the local comparisons in [middlepartial](../../middlepartial/sources.md).
* Each row 66–108 is nonzero off the same event, by the one-window test. Any individual S row through 108 is fixed given $T_0$ and the earlier coins. If nonzero it has a short unit by the paired-coordinate test and its T1 product is uniform. If zero its product is zero. This last assertion uses just the marginal and also applies to row 65.

## Ordinary openings and the dense E1 charge

For blocks 0–11 use [the top-free slot test](../../pointcost/projected_slots.md). At least 1,001 root rows are active, more than the sufficient 913. For blocks 14 and 15 take a pair of rows $r,r+11$ with aligned complete labels. Use $r\in\{66,67,68\}$ and $\{96,97,98\}$ respectively. There are 67 and 56 disjoint label pairs within the respective tests. In a given field every pair of rank below two consumes at least one rank deficit by subadditivity over disjoint pairs. Since the combined deficit is at most 47, each block has a pair independent in both fields. These choices use M only.

The [block-14 difference argument](../../fullcost/inputs.md#opening-moments) now applies twice. Each chosen difference has the same 176 by 128 Boolean submatrix with column codimension at least 49 in the pivot test. When the second row is 109 the aligned slots are all in its T0 part. Its suffix is fixed before the fresh E1 point, as in [the earlier energy calculation](../../fullcost/estimates.md#openings-t1-and-the-suffix). Test the difference polynomial before that point. It is enough for the chosen Boolean evaluations to witness each required nonzero polynomial. Blocks 16–22 either have a live T1 half or vanish. For zero blocks use centered opening deviation zero as an upper replacement. Blocks 23–29 have live halves by the late test. Use [the live-half bound](../../shifts/argument.md) on these blocks. Blocks 12 and 13 retain the separate joint charge.

For each dense E1 resource from rows 65–109 use [the single-label comparison](../../earlierenergy/earlier.md#e1-and-the-suffix) if the row has any complete active label. The comparison uses a marginal label and includes its failure term. Charge the general caps $(14336,103000)$ otherwise. Defective rows have disjoint sets of complete zero labels. Each interior defect needs at least 22 labels and either boundary needs eleven. With at most 23 zero labels the defects are contained in one interior row or the two boundary rows. In a high column of residue $a=\lfloor v_2/32\rfloor$ the E1 resources have row index $a\bmod16$. Thus at most one is defective there. One can take the worst total increment among a single residue or residues 1 and 13 together, adding the positive increases over the columns of the indicated residues. This uses no randomness in the placement of defects.

[The arithmetic log](observations.log) includes the common union bound for ordinary openings and separate small activity losses. The ideal-law applications, including the identification of the observed rows, are written arguments.
