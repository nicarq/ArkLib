# Bounding dependent digits at the common endpoint

[Inputs and rank](rank.md) · [support count](isolation.json) · [rational arithmetic](joint.py)

## Four fresh blocks in the comparison

After the B1 replacement, vary the early T1 raw groups of S2 blocks 18 through 21. They use disjoint groups from T1 rows 20 through 52, hence $P$ slots $40,42,\ldots,104$. The first F0 map only reads slots below 32. In the inactive case those varying slots multiply zero in the fourth B1 slice. S1 and later T1 remain fixed. The four full digit blocks are dominated by independent balanced base-16 digits at a single density cost $(2^{32}/q)^{4\cdot64\cdot256}<1.002$. This substitution is only made when bounding the partial moment. It is unnecessary for the one-block rank count.

On each relevant response position $j$ the preceding calculation gives
$$
 z_j=a_j+\sum_{b=18}^{21} C_b\psi(x_{b,j}).
$$
Here $x_{b,j}$ are independent vectors of 128 logical digits. The four fixed challenges are shared among positions. All translations are fixed before sampling the fresh endpoint. Use the integer lift and balanced digits modulo 4096 as in [the earlier comparison](../zrows/argument.md). The low digit retains its 464-bit coset bound conditional on all but one source. The [two-sample determinant argument](../zrows/partials.md) applies to the law with all four sources random, since every low linear projection still has atom at most $2^{-12}$ by averaging. Use the same choice of one complete triple per eight-column tile. The three rows have disjoint positions. At this point only the reference law has independent rows conditional on the translations and earlier coins.

## A second estimate for bad bottom axes

The sixteen pairs of logical lanes use coefficient sets
$$
 H_k=\{4k+d+64e:0\le d<4,\ 0\le e<2\},\qquad 0\le k<16 .
$$
These are the indices of the **output digits** before their next packing. For each $d$ require at least one of the four challenges to contain a signed position $p$ with no other support point in the four residues $p-d,\ldots,p-d+3$ modulo 64. This excludes the other lift of $p$ as well. The choices can depend on $d$.

For a target $a=4k+d+64e$ vary the physical input coordinate $a-p\bmod128$ in this challenge's block. Among $H_k$ it affects exactly the targeted output, with coefficient $1$ or $-1$ from the challenge sign and negacyclic wrap. Different targets must have different source coordinates within a block. This construction is simultaneous for the four targets in either one of the two lanes. No common choice is needed across different Fourier directions.

Fix any nonzero pair direction over $K=\mathbb F_{q^4}$ and a lane where it is nonzero. Work on a regular endpoint so the low column's weight is nonzero. Fix the contributions of all other variables. In the [sum and difference packing](../independent/sources/akita-types/src/field_reduction.rs#L185) a chosen physical input uses either one logical scalar or a pair. Treat distinct logical groups separately. For a single selected output from a pair also record the other physical input exactly, since it might affect other targets. Record the first carry $\lfloor(z+8)/16\rfloor$ of every targeted scalar. This fixes its middle and high digits. For every such record and a prescribed value of the directional tile sum the four low digits in the chosen lane are unique. Indeed the other lane and all higher contributions are fixed. Multiplication by the low weight and the direction coordinate is injective in $K$, and the four coordinates are in a basis. The four integers are now specified by low digits and carries. This determines the chosen physical inputs and, by invertibility, the underlying logical variables.

The number of possible records divided by the size of each logical domain is bounded as follows.

| Selected inputs | Recorded values | Count ratio |
|---|---|---:|
| One singleton | Its carry | $2/16$ |
| One member of a pair | Other signed sum or difference and its carry-adjusted companion's first carry | $73/256$ |
| Both members of a pair | Two carries | $9/256$ |

For the second line, after recording the untargeted companion, its effect is just part of the offset. For a fixed value of the companion the varying signed input advances in steps of two. A consecutive interval with $l$ such values meets at most $1+\lceil(l-1)/8\rceil$ carry bins. The lengths run through $1,2,\ldots,16,15,\ldots,1$. Sum the maximum separately for each companion value. This gives $31+29+13=73$, allowing even a different carry offset at every companion value. A single common offset would give only 60 and need not apply. The other ratios are at most $(73/256)$ or $(73/256)^2$ for one or two targeted inputs. The count over four targets is at most $(73/256)^4<2^{-7}$ of the choices.

All bounds are independent of the other tiles. They permit correlations within the digit triple and between the two lanes. The projected collision bound uses the maximum atom, since collision is bounded by maximum atom.

## Counting challenges and averaging scores

A support induces 64 counts in $\{0,1,2\}$ by reduction modulo 64. Each count one has multiplicity two. For a fixed $d$, reject a cyclic four-window with total one and its unique point at offset $d$. [The dynamic program](isolation.py) records the first three symbols, the current last three symbols and weight. It appends the first three again without weight or multiplicity to check exactly the wrap windows. For either end offset the number of failing supports is 113577947161057447039236992. For either interior offset it is 1400386181786610380393852800. Divide by $2^{98}$ for an upper bound under the actual subset of supports. Raise each bound to the fourth power for the four independent one-draw challenges and sum over the four offsets. The failure probability is below $2^{-30}$. This is before selection and the fresh endpoint.

Let $Q=q^4$. Use the [recurrence](../zrows/partials.md#the-six-upper-axes) $N_{j,k}^{(a)}$ with $a$ initial collision bits. For the full eight-coordinate pair on good bottom axes its unnormalized chi-square score integral is bounded by the previous $S<2^{-41}$. For a projection onto $k=2$ or $4$ of the physical scalars restrict to one face with five free upper axes. The unused sixth axis supplies a common scale, as in the [one-axis argument](../zrows/partials.md#exactly-one-degenerate-coordinate). Each nontrivial scalar character lifts to a nonzero pair direction. Thus the projection score integral over the upper axes, conditional on any bottom axes with the claimed collision bound, is at most
$$
 S_{k,a}=(q^k-1)((Q-1)/(Q-2))^6 N_{5,1}^{(a)} .
$$
For $a=11$ these save at least 87 and 151 bits for $k=4,2$ respectively.

## Joint comparison for two or three rows

Use $n=2$ or $3$. Within a row split each pair into equal groups of $k$ physical scalars, $g=128/k$ groups in total. Apply Hölder with equal weights across the $g$ groups. For a single group with density $d$ relative to uniform and score $D$, at the amplified tilt the needed inequality is
$$
 (\mathbb E_{\rm unif} d f)^n\le (1+D)\mathbb E_{\rm unif} f^n .
$$
For two rows this is Cauchy–Schwarz. For three rows use Hölder and $(\mathbb E d^{3/2})^2\le\mathbb E d^2\,\mathbb E d$. A finite equivalent for positive moments is [tripleMoment](Three.lean). Multiply the row factors at fixed endpoint using the independent reference rows, and apply AM–GM to the $ng$ score factors. This costs $W_k=M_1(ngt)^{1/g}$ times one plus the average score. $M_1$ is the [centered grid bound](../nine/arithmetic.md). No independence among physical groups is used.

On a regular endpoint class of mass at most $m$, let $D_0=48\cdot64\cdot6\cdot2^{24}/Q$ bound bottom failure, using three rows even for the two-row calculation. Put $W_*=\exp(nt(344960-115248))$. On passing bottom axes the unnormalized integral is at most
$$
 A=\min\{W_8(m+S), W_4(m+S_{4,11}), W_2(m+S_{2,11})\}.
$$
On failing bottom axes we can use either the full charge or the carry estimate. Its failure under the challenge distribution costs at most $2^{-30}D_0$ since the determinant bound holds at each fixed challenge choice. On success the projected score estimate is uniform at every fixed regular bottom value, so it can be multiplied by $D_0$. The resulting expression is
$$
 L=\min\{D_0W_*,\ W_4(\min(m,D_0)+D_0 S_{4,7})+\min(m,2^{-30}D_0)W_*\}.
$$
The factor inside the class is $\min(W_*,1.002(A+L)/m)$. The product with $m$ bounds a joint integral. All earlier comparisons are uniform in these L2 challenges. The recorded candidate band bounds are conditional upper bounds at each relevant earlier setup and endpoint. One must integrate with the original challenge law before applying the first-success multiplier. For the class with one degenerate axis use the earlier one-block argument, 48 groups instead of 32 in the union over pairs, and $W_4$ with the current $n$. Row 3 has the same phase as row 0. No support-window condition is needed in this class.

## Less waste on exceptional scalar projections

For rows 8 and 11 keep the [previous strong tests](../seven/energy.md) and the original row-11 scalar density test. Whenever a regular branch would otherwise leave one of these partials uncontrolled, test its four scalar projections by chi-square at threshold $\gamma$. Let $F_8$ denote the [previous scalar failure bound](../zrows/eight.py) at $1/8$ for row 8. Let $S_{11}$ denote the [previous summed score](../nine/argument.md#mixing-the-direct-bits-at-one-common-endpoint) for row 11. By the common-scale argument, the union of scalar failures at threshold $\gamma$ has mass at most
$$
 [F_8/8+4S_{11}(q-1)/(Q-1)]/\gamma.
$$
For $\gamma=1/8$ this is below $2^{-152}$. At $\gamma=32$ it is below $2^{-160}$. Use the first threshold on the usual regular branches, the second on the extra branches of mass $2^{-152}$, then pay both maxima on the final branches of mass $2^{-160}$, keeping row 8 strong if it was already strong. In additional branches use the weaker scalar estimate also for a row-11 partial that had a better bound, provided the scalar test passes. Its failure is always included in the union.

At the side tilt $s$, eight equal Hölder weights within each independent pair and scalar Cauchy–Schwarz cost $(1+\gamma)^8 M_1(16s)^{1/16}$ for row 8. For row 11 use the [half calculation](../nine/arithmetic.md#the-half-bounds), giving $(1+\gamma)^4 M_1(32s)^{1/32}+2^{-500}e^{2s\cdot114912}$. The leakage term remains inside the comparison. The endpoint classes use upper bounds on intersections, without multiplying dependent probabilities.
